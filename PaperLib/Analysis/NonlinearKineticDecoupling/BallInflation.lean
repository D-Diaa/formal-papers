module

public import PaperLib.Analysis.NonlinearKineticDecoupling.DualTubes

import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Continuous Global Ball Inflation for Paraboloid Decoupling

This module proves Bourgain–Demeter's continuous ball-inflation inequality for $\nu$-transverse
families of paraboloid ball caps:
- `paraboloidCriticalReal` $p_c(d) = \frac{2(d+1)}{d-1}$ and `paraboloidInflationExp`
  $q(d) = \frac{2(d+1)}{d}$;
- `multilinearAvgNorm`: global multilinear $L^{p_c}$ integral of weighted $L^q$ averages;
- Exact $\theta = 1/2$ log-convexity interpolation (`multilinearAvgNorm_interp_le`) and Minkowski
  decoupling-ready Factor-2 bound (`multilinearAvgNorm_pc_le`);
- `localBallInflation` on $\overline{B}(x_0, r^2)$ via dyadic pigeonholing,
  `weightedAvgLp_le_tube_sum`, and `multilinearKakeya_euclid_radius`;
- `globalBallInflation`: integrating `localBallInflation` over $x_0 \in \mathbb{R}^d$ via Tonelli.
-/

@[expose] public section

open MeasureTheory Filter Complex ContinuousLinearMap FourierTransform
open PaperLib.Analysis.NonlinearKineticDecoupling
open scoped ENNReal NNReal SchwartzMap Convolution RealInnerProductSpace Real ContDiff

namespace MeasureTheory

section ExponentsAndHelpers

/-- Real-valued critical decoupling exponent $p_c(d) = \frac{2(d+1)}{d-1}$ for the paraboloid in
$\mathbb{R}^d$ ($d \ge 2$). -/
noncomputable def paraboloidCriticalReal (d : ℕ) : ℝ :=
  2 * ((d : ℝ) + 1) / ((d : ℝ) - 1)

lemma paraboloidCriticalReal_def (d : ℕ) :
    paraboloidCriticalReal d = 2 * ((d : ℝ) + 1) / ((d : ℝ) - 1) :=
  rfl

@[simp] lemma paraboloidCriticalReal_two : paraboloidCriticalReal 2 = 6 := by
  unfold paraboloidCriticalReal; norm_num

/-- Ball-inflation exponent $q(d) = \frac{2(d+1)}{d}$ satisfying
$\frac{1}{q(d)} = \frac{1}{2}\cdot\frac{1}{2} + \frac{1}{2}\cdot\frac{1}{p_c(d)}$. -/
noncomputable def paraboloidInflationExp (d : ℕ) : ℝ :=
  2 * ((d : ℝ) + 1) / (d : ℝ)

lemma paraboloidInflationExp_def (d : ℕ) :
    paraboloidInflationExp d = 2 * ((d : ℝ) + 1) / (d : ℝ) :=
  rfl

@[simp] lemma paraboloidInflationExp_two : paraboloidInflationExp 2 = 3 := by
  unfold paraboloidInflationExp; norm_num

lemma paraboloidCriticalReal_gt_two {d : ℕ} (hd : 2 ≤ d) :
    2 < paraboloidCriticalReal d := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold paraboloidCriticalReal
  rw [lt_div_iff₀ (by linarith)]
  linarith

lemma paraboloidInflationExp_gt_two {d : ℕ} (hd : 2 ≤ d) :
    2 < paraboloidInflationExp d := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold paraboloidInflationExp
  rw [lt_div_iff₀ (by linarith)]
  linarith

lemma paraboloidInflationExp_lt_critical {d : ℕ} (hd : 2 ≤ d) :
    paraboloidInflationExp d < paraboloidCriticalReal d := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold paraboloidInflationExp paraboloidCriticalReal
  exact div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)

lemma paraboloidInflationExp_inv_interp {d : ℕ} (hd : 2 ≤ d) :
    1 / paraboloidInflationExp d =
      (1 - (1 / 2 : ℝ)) / 2 + (1 / 2 : ℝ) / paraboloidCriticalReal d := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold paraboloidInflationExp paraboloidCriticalReal
  field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) + 1 ≠ 0 by linarith,
    show (d : ℝ) - 1 ≠ 0 by linarith]
  ring

lemma paraboloidCriticalReal_div_d {d : ℕ} (hd : 2 ≤ d) :
    paraboloidCriticalReal d / (d : ℝ) = paraboloidInflationExp d / ((d : ℝ) - 1) := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold paraboloidCriticalReal paraboloidInflationExp
  field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) - 1 ≠ 0 by linarith]

lemma ofReal_paraboloidCriticalReal {d : ℕ} (hd : 2 ≤ d) :
    ENNReal.ofReal (paraboloidCriticalReal d) = paraboloidCriticalExponent (d - 1) := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hto : (paraboloidCriticalExponent (d - 1)).toReal = paraboloidCriticalReal d := by
    rw [paraboloidCriticalExponent_toReal, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    unfold paraboloidCriticalReal
    field_simp [show (d : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [← hto, ENNReal.ofReal_toReal (paraboloidCriticalExponent_ne_top (by omega))]

/-- Power of a finite product in `ℝ≥0∞` distributes over factors for `0 ≤ r`. -/
lemma ennreal_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, ENNReal.mul_rpow_of_nonneg _ _ hr, ih, Finset.prod_insert hat]

/-- Subadditivity of `ℝ≥0∞`-valued sums over a finite `biUnion`. -/
lemma finset_sum_biUnion_le {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ≥0∞) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s' his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have hunion : ∑ a ∈ t i ∪ s'.biUnion t, f a ≤
        ∑ a ∈ t i, f a + ∑ a ∈ s'.biUnion t, f a := by
      have h1 := Finset.sum_union_inter (s₁ := t i) (s₂ := s'.biUnion t) (f := f)
      exact le_self_add.trans_eq h1
    exact hunion.trans (add_le_add_right ih _)

/-- Universal finite-sum rpow bound `(∑ i ∈ s, u i) ^ p ≤ |s| ^ p * ∑ i ∈ s, u i ^ p` in `ℝ≥0∞`
for any `p > 0`. -/
lemma finset_sum_rpow_le_card_rpow_mul_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ≥0∞)
    {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ s, u i) ^ p ≤ (s.card : ℝ≥0∞) ^ p * ∑ i ∈ s, u i ^ p := by
  classical
  by_cases hs : s.Nonempty
  · have hle : ∑ i ∈ s, u i ≤ (s.card : ℝ≥0∞) * s.sup u := by
      calc ∑ i ∈ s, u i
          ≤ ∑ _i ∈ s, s.sup u := Finset.sum_le_sum fun i hi ↦ Finset.le_sup (f := u) hi
        _ = (s.card : ℝ≥0∞) * s.sup u := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsup_le : (s.sup u) ^ p ≤ ∑ i ∈ s, u i ^ p := by
      obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup s hs u
      rw [hmax]
      exact Finset.single_le_sum (f := fun i ↦ u i ^ p) (fun _ _ ↦ zero_le) hi₀
    calc (∑ i ∈ s, u i) ^ p
        ≤ ((s.card : ℝ≥0∞) * s.sup u) ^ p := ENNReal.rpow_le_rpow hle hp.le
      _ = (s.card : ℝ≥0∞) ^ p * (s.sup u) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp.le
      _ ≤ (s.card : ℝ≥0∞) ^ p * ∑ i ∈ s, u i ^ p := by gcongr
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [hp]

/-- Discrete Hölder comparison `finsetL2Norm s a ≤ |s|^{1/2 - 1/q} * (∑ a_i^q)^{1/q}`
for `2 ≤ q`. -/
lemma finsetL2Norm_le_card_rpow_mul_lq {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    {q : ℝ} (hq : 2 ≤ q) :
    finsetL2Norm s a ≤
      (s.card : ℝ≥0∞) ^ (1 / 2 - 1 / q) * (∑ i ∈ s, a i ^ q) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := by linarith
  rcases eq_or_lt_of_le hq with rfl | hq2
  · rw [sub_self, ENNReal.rpow_zero, one_mul, finsetL2Norm_def]
    exact le_of_eq (congrArg (· ^ (1 / 2 : ℝ))
      (Finset.sum_congr rfl fun i _ ↦ (ENNReal.rpow_natCast (a i) 2).symm))
  · let p' : ℝ := q / 2
    let r' : ℝ := q / (q - 2)
    have hconj : p'.HolderConjugate r' := by
      refine Real.holderConjugate_iff.mpr ⟨by dsimp only [p']; linarith, ?_⟩
      dsimp only [p', r']; field_simp [hq0.ne', (sub_pos.mpr hq2).ne']; ring
    have hholder := ENNReal.inner_le_Lp_mul_Lq s (fun i ↦ a i ^ 2) (fun _ ↦ (1 : ℝ≥0∞)) hconj
    have hL : ∑ i ∈ s, a i ^ 2 * (1 : ℝ≥0∞) = ∑ i ∈ s, a i ^ 2 := by
      simp_rw [mul_one]
    have hR1 : (∑ i ∈ s, (a i ^ 2) ^ p') ^ (1 / p') = (∑ i ∈ s, a i ^ q) ^ (2 / q) := by
      have harg : ∑ i ∈ s, (a i ^ 2) ^ p' = ∑ i ∈ s, a i ^ q := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1; dsimp only [p']; push_cast; ring
      rw [harg]
      congr 1; dsimp only [p']; field_simp [hq0.ne']
    have hR2 : (∑ _i ∈ s, (1 : ℝ≥0∞) ^ r') ^ (1 / r') = (s.card : ℝ≥0∞) ^ (1 - 2 / q) := by
      simp only [ENNReal.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; dsimp only [r']; field_simp [hq0.ne', (sub_pos.mpr hq2).ne']
    rw [hL, hR1, hR2] at hholder
    rw [finsetL2Norm_def]
    calc (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ)
        ≤ ((∑ i ∈ s, a i ^ q) ^ (2 / q) * (s.card : ℝ≥0∞) ^ (1 - 2 / q)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hholder (by positivity)
      _ = (∑ i ∈ s, a i ^ q) ^ ((2 / q) * (1 / 2)) *
            (s.card : ℝ≥0∞) ^ ((1 - 2 / q) * (1 / 2)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      _ = (s.card : ℝ≥0∞) ^ (1 / 2 - 1 / q) * (∑ i ∈ s, a i ^ q) ^ (1 / q) := by
          rw [mul_comm]
          congr 2 <;> ring

/-- Cauchy–Schwarz for `finsetL2Norm` of square-root products. -/
lemma finsetL2Norm_rpow_half_mul_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ≥0∞) :
    finsetL2Norm s (fun i ↦ a i ^ (1 / 2 : ℝ) * b i ^ (1 / 2 : ℝ)) ≤
      finsetL2Norm s a ^ (1 / 2 : ℝ) * finsetL2Norm s b ^ (1 / 2 : ℝ) := by
  classical
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hholder := ENNReal.inner_le_Lp_mul_Lq s a b hconj
  have hsq : ∀ i, (a i ^ (1 / 2 : ℝ) * b i ^ (1 / 2 : ℝ)) ^ 2 = a i * b i := fun i ↦ by
    rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul]
    norm_num
  have hp2 : ∀ c : ι → ℝ≥0∞, ∑ i ∈ s, c i ^ (2 : ℝ) = ∑ i ∈ s, c i ^ 2 := fun c ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.rpow_natCast]; norm_num
  rw [hp2 a, hp2 b] at hholder
  rw [finsetL2Norm_def, finsetL2Norm_def, finsetL2Norm_def]
  simp_rw [hsq]
  calc (∑ i ∈ s, a i * b i) ^ (1 / 2 : ℝ)
      ≤ ((∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) * (∑ i ∈ s, b i ^ 2) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hholder (by positivity)
    _ = ((∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
          ((∑ i ∈ s, b i ^ 2) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)

/-- Generalized `k`-fold Hölder inequality in `ℝ≥0∞` over a finite set `s`. -/
lemma lintegral_prod_le_prod_lintegral_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (hs : s.Nonempty) (h : ι → α → ℝ≥0∞)
    (hm : ∀ i ∈ s, AEMeasurable (h i) μ) :
    ∫⁻ x, ∏ i ∈ s, h i x ∂μ ≤
      ∏ i ∈ s, (∫⁻ x, h i x ^ (s.card : ℝ) ∂μ) ^ (1 / (s.card : ℝ)) := by
  classical
  induction s using Finset.induction_on generalizing h with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have ht_pos : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.mpr ht.card_pos
      let n : ℝ := (t.card : ℝ) + 1
      have hn_pos : 0 < n := by positivity
      have hcard : ((insert a t).card : ℝ) = n := by
        rw [Finset.card_insert_of_notMem hat, Nat.cast_add, Nat.cast_one]
      have hconj : n.HolderConjugate (n / (t.card : ℝ)) := by
        refine Real.holderConjugate_iff.mpr ⟨by dsimp only [n]; linarith, ?_⟩
        dsimp only [n]; field_simp [ht_pos.ne', hn_pos.ne']; ring
      have ha_m : AEMeasurable (h a) μ := hm a (Finset.mem_insert_self a t)
      have ht_m : ∀ i ∈ t, AEMeasurable (h i) μ := fun i hi ↦ hm i (Finset.mem_insert_of_mem hi)
      have hprod_m : AEMeasurable (fun x ↦ ∏ i ∈ t, h i x) μ :=
        Finset.aemeasurable_fun_prod t ht_m
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj ha_m hprod_m
      have hpow_prod : ∀ x, (∏ i ∈ t, h i x) ^ (n / (t.card : ℝ)) =
          ∏ i ∈ t, h i x ^ (n / (t.card : ℝ)) := fun x ↦
        ennreal_finset_prod_rpow t (fun i ↦ h i x) (by positivity)
      have hih := ih ht (fun i x ↦ h i x ^ (n / (t.card : ℝ)))
        (fun i hi ↦ (ht_m i hi).pow_const _)
      have hih_simp :
          (∏ i ∈ t, (∫⁻ x, (h i x ^ (n / (t.card : ℝ))) ^ (t.card : ℝ) ∂μ) ^
            (1 / (t.card : ℝ))) ^ (1 / (n / (t.card : ℝ))) =
          ∏ i ∈ t, (∫⁻ x, h i x ^ n ∂μ) ^ (1 / n) := by
        rw [ennreal_finset_prod_rpow t _ (by positivity)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← ENNReal.rpow_mul, show (1 / (t.card : ℝ)) * (1 / (n / (t.card : ℝ))) = 1 / n by
          field_simp [ht_pos.ne', hn_pos.ne']]
        congr 1
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.rpow_mul, div_mul_cancel₀ n ht_pos.ne']
      rw [hcard]
      simp_rw [Finset.prod_insert hat]
      calc ∫⁻ x, h a x * ∏ i ∈ t, h i x ∂μ
          ≤ (∫⁻ x, h a x ^ n ∂μ) ^ (1 / n) *
              (∫⁻ x, (∏ i ∈ t, h i x) ^ (n / (t.card : ℝ)) ∂μ) ^
                (1 / (n / (t.card : ℝ))) := h1
        _ = (∫⁻ x, h a x ^ n ∂μ) ^ (1 / n) *
              (∫⁻ x, ∏ i ∈ t, h i x ^ (n / (t.card : ℝ)) ∂μ) ^
                (1 / (n / (t.card : ℝ))) := by simp_rw [hpow_prod]
        _ ≤ (∫⁻ x, h a x ^ n ∂μ) ^ (1 / n) *
              (∏ i ∈ t, (∫⁻ x, (h i x ^ (n / (t.card : ℝ))) ^ (t.card : ℝ) ∂μ) ^
                (1 / (t.card : ℝ))) ^ (1 / (n / (t.card : ℝ))) := by
            gcongr
        _ = (∫⁻ x, h a x ^ n ∂μ) ^ (1 / n) * ∏ i ∈ t, (∫⁻ x, h i x ^ n ∂μ) ^ (1 / n) := by
            rw [hih_simp]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      simp

/-- $d$-fold Hölder inequality in `ℝ≥0∞` over `Fin d` ($d \ge 1$). -/
lemma lintegral_prod_le_prod_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {d : ℕ} (hd : 0 < d) (h : Fin d → α → ℝ≥0∞) (hm : ∀ j, AEMeasurable (h j) μ) :
    ∫⁻ x, ∏ j : Fin d, h j x ∂μ ≤
      ∏ j : Fin d, (∫⁻ x, h j x ^ (d : ℝ) ∂μ) ^ (1 / (d : ℝ)) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hres := lintegral_prod_le_prod_lintegral_finset μ Finset.univ hne h
    (fun j _ ↦ hm j)
  simpa [Finset.card_univ, Fintype.card_fin] using hres

/-- Elementary power-of-two ceiling bound via Bernoulli's inequality: for any `α > 0`, every
`R ≥ 1` admits `N ≥ 1` with `R ≤ 2 ^ N` and `(N : ℝ) + 1 ≤ C * R ^ α`. -/
lemma exists_pow_two_ge_with_poly_log {α : ℝ} (hα : 0 < α) :
    ∃ C > (0 : ℝ), ∀ R : ℝ, 1 ≤ R →
      ∃ N : ℕ, 1 ≤ N ∧ R ≤ (2 : ℝ) ^ N ∧ ((N : ℝ) + 1) ≤ C * R ^ α := by
  let b : ℝ := (2 : ℝ) ^ α - 1
  have hb_pos : 0 < b := sub_pos.mpr (Real.one_lt_rpow one_lt_two hα)
  let C : ℝ := 2 + b⁻¹ * (4 : ℝ) ^ α
  refine ⟨C, by positivity, fun R hR ↦ ?_⟩
  let m : ℕ := Nat.ceil R
  have hm_ge : R ≤ (m : ℝ) := Nat.le_ceil R
  have hm_lt : (m : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
  let N₀ : ℕ := Nat.clog 2 m
  let N : ℕ := max 1 N₀
  refine ⟨N, le_max_left 1 N₀, ?_, ?_⟩
  · have h1 : m ≤ 2 ^ N₀ := Nat.le_pow_clog one_lt_two m
    have h2 : 2 ^ N₀ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (le_max_right 1 N₀)
    have h1' : (m : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast h1.trans h2
    linarith
  · have h2N₀_le : (2 : ℝ) ^ N₀ ≤ 4 * R := by
      rcases Nat.eq_zero_or_pos N₀ with h0 | hpos
      · rw [h0, pow_zero]; linarith
      · have hm_gt1 : 1 < m := by
          by_contra hm1
          have hmle : m ≤ 1 := by omega
          have hclog0 : Nat.clog 2 m = 0 := by
            interval_cases m <;> simp
          exact hpos.ne' hclog0
        have hpred : 2 ^ (N₀ - 1) < m := Nat.pow_pred_clog_lt_self 2 hm_gt1
        have hpred' : (2 : ℝ) ^ (N₀ - 1) < (m : ℝ) := by exact_mod_cast hpred
        have hpow_eq : (2 : ℝ) ^ N₀ = 2 * (2 : ℝ) ^ (N₀ - 1) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          rw [hk, Nat.succ_sub_one, pow_succ, mul_comm]
        linarith
    have hbern : 1 + (N₀ : ℝ) * b ≤ (1 + b) ^ N₀ := one_add_mul_le_pow (by linarith) N₀
    have h1b : (1 + b) ^ N₀ = ((2 : ℝ) ^ N₀) ^ α := by
      have : 1 + b = (2 : ℝ) ^ α := by dsimp only [b]; ring
      rw [this, ← Real.rpow_natCast ((2 : ℝ) ^ α) N₀, ← Real.rpow_mul (by norm_num),
        mul_comm α (N₀ : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hNb : (N₀ : ℝ) * b ≤ (4 : ℝ) ^ α * R ^ α := by
      calc (N₀ : ℝ) * b
          ≤ (1 + b) ^ N₀ := by linarith
        _ = ((2 : ℝ) ^ N₀) ^ α := h1b
        _ ≤ (4 * R) ^ α := Real.rpow_le_rpow (by positivity) h2N₀_le hα.le
        _ = (4 : ℝ) ^ α * R ^ α := Real.mul_rpow (by norm_num) (by linarith)
    have hN₀_le : (N₀ : ℝ) ≤ b⁻¹ * (4 : ℝ) ^ α * R ^ α := by
      have := (le_div_iff₀ hb_pos).mpr hNb
      rwa [div_eq_inv_mul, ← mul_assoc] at this
    have hN_le : (N : ℝ) ≤ (N₀ : ℝ) + 1 := by
      have : N ≤ N₀ + 1 := max_le (by omega) (by omega)
      exact_mod_cast this
    have h1_le : (1 : ℝ) ≤ R ^ α := Real.one_le_rpow hR hα.le
    dsimp only [C]
    nlinarith

/-- Dyadic band coverage: for `N ≥ 1` and `M > 0`, every `x ∈ [2^{-N} M, M]` lies in
`[2^{-(k+1)} M, 2^{-k} M]` for some `k : Fin N`. -/
lemma exists_dyadic_band {N : ℕ} (hN : 1 ≤ N) {M x : ℝ} (_hM : 0 < M)
    (hlo : (2 : ℝ) ^ (-(N : ℝ)) * M ≤ x) (hhi : x ≤ M) :
    ∃ k : Fin N,
      (2 : ℝ) ^ (-((k : ℝ) + 1)) * M ≤ x ∧ x ≤ (2 : ℝ) ^ (-(k : ℝ)) * M := by
  induction N with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · simpa using hlo
      · simpa using hhi
    | succ m =>
      by_cases hle : x ≤ (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) * M
      · refine ⟨⟨m + 1, by omega⟩, ?_, ?_⟩
        · have heq : -(((⟨m + 1, by omega⟩ : Fin (m + 2)) : ℝ) + 1) =
              -((m + 2 : ℕ) : ℝ) := by push_cast; ring
          rw [heq]; exact hlo
        · exact hle
      · have hgt : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) * M ≤ x := le_of_not_ge hle
        obtain ⟨k, hk1, hk2⟩ := ih (by omega) hgt
        exact ⟨⟨k.val, by omega⟩, hk1, hk2⟩

end ExponentsAndHelpers

section MultilinearAvgNorm

/-- Global multilinear $L^{p_c}$ norm of weighted $L^q$ averages of $d$ cap families. -/
noncomputable def multilinearAvgNorm {d : ℕ} (q r E : ℝ)
    (S : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (F : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) → ℂ) : ℝ≥0∞ :=
  (∫⁻ x : EuclideanSpace ℝ (Fin d),
    ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ weightedAvgLp q r E (F j c) x) ^
      (paraboloidCriticalReal d / (d : ℝ))) ^ (1 / paraboloidCriticalReal d)

lemma multilinearAvgNorm_def {d : ℕ} (q r E : ℝ)
    (S : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (F : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) → ℂ) :
    multilinearAvgNorm q r E S F =
      (∫⁻ x : EuclideanSpace ℝ (Fin d),
        ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ weightedAvgLp q r E (F j c) x) ^
          (paraboloidCriticalReal d / (d : ℝ))) ^ (1 / paraboloidCriticalReal d) :=
  rfl

/-- Exact $\theta = 1/2$ log-convexity interpolation of `multilinearAvgNorm` at `q(d)` between `2`
and `p_c(d)`. -/
lemma multilinearAvgNorm_interp_le {d : ℕ} (hd : 2 ≤ d) {r E : ℝ} (hr : 0 < r)
    (S : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (F : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hF : ∀ j, ∀ c ∈ S j, Measurable (F j c)) :
    multilinearAvgNorm (paraboloidInflationExp d) r E S F ≤
      multilinearAvgNorm 2 r E S F ^ (1 / 2 : ℝ) *
        multilinearAvgNorm (paraboloidCriticalReal d) r E S F ^ (1 / 2 : ℝ) := by
  set pc : ℝ := paraboloidCriticalReal d
  set q : ℝ := paraboloidInflationExp d
  have hpc_gt2 : 2 < pc := paraboloidCriticalReal_gt_two hd
  have hpc0 : 0 < pc := by linarith
  have hq0 : 0 < q := by linarith [paraboloidInflationExp_gt_two hd]
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hinv : 1 / q = (1 - (1 / 2 : ℝ)) / 2 + (1 / 2 : ℝ) / pc :=
    paraboloidInflationExp_inv_interp hd
  let g2 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
    (∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ weightedAvgLp 2 r E (F j c) x) ^
      (pc / (d : ℝ))) ^ (1 / 2 : ℝ)
  let gpc : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
    (∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ weightedAvgLp pc r E (F j c) x) ^
      (pc / (d : ℝ))) ^ (1 / 2 : ℝ)
  have hpt : ∀ x,
      ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ weightedAvgLp q r E (F j c) x) ^
        (pc / (d : ℝ)) ≤ g2 x * gpc x := fun x ↦ by
    have hj : ∀ j : Fin d,
        finsetL2Norm (S j) (fun c ↦ weightedAvgLp q r E (F j c) x) ^ (pc / (d : ℝ)) ≤
          (finsetL2Norm (S j) (fun c ↦ weightedAvgLp 2 r E (F j c) x) ^ (pc / (d : ℝ))) ^
            (1 / 2 : ℝ) *
          (finsetL2Norm (S j) (fun c ↦ weightedAvgLp pc r E (F j c) x) ^ (pc / (d : ℝ))) ^
            (1 / 2 : ℝ) := fun j ↦ by
      have hL2 : finsetL2Norm (S j) (fun c ↦ weightedAvgLp q r E (F j c) x) ≤
          finsetL2Norm (S j) (fun c ↦ weightedAvgLp 2 r E (F j c) x) ^ (1 / 2 : ℝ) *
            finsetL2Norm (S j) (fun c ↦ weightedAvgLp pc r E (F j c) x) ^ (1 / 2 : ℝ) := by
        calc finsetL2Norm (S j) (fun c ↦ weightedAvgLp q r E (F j c) x)
            ≤ finsetL2Norm (S j) (fun c ↦
                weightedAvgLp 2 r E (F j c) x ^ (1 / 2 : ℝ) *
                  weightedAvgLp pc r E (F j c) x ^ (1 / 2 : ℝ)) := by
              refine finsetL2Norm_mono fun c hc ↦ ?_
              have h1 := weightedAvgLp_interp_le (E := E) zero_lt_two hpc0 hq0 hθ hinv hr
                (hF j c hc).eNorm.aemeasurable x
              rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
              exact h1
          _ ≤ finsetL2Norm (S j) (fun c ↦ weightedAvgLp 2 r E (F j c) x) ^ (1 / 2 : ℝ) *
                finsetL2Norm (S j) (fun c ↦ weightedAvgLp pc r E (F j c) x) ^ (1 / 2 : ℝ) :=
              finsetL2Norm_rpow_half_mul_le (S j) _ _
      calc finsetL2Norm (S j) (fun c ↦ weightedAvgLp q r E (F j c) x) ^ (pc / (d : ℝ))
          ≤ (finsetL2Norm (S j) (fun c ↦ weightedAvgLp 2 r E (F j c) x) ^ (1 / 2 : ℝ) *
              finsetL2Norm (S j) (fun c ↦ weightedAvgLp pc r E (F j c) x) ^ (1 / 2 : ℝ)) ^
              (pc / (d : ℝ)) :=
            ENNReal.rpow_le_rpow hL2 (by positivity)
        _ = (finsetL2Norm (S j) (fun c ↦ weightedAvgLp 2 r E (F j c) x) ^ (pc / (d : ℝ))) ^
              (1 / 2 : ℝ) *
            (finsetL2Norm (S j) (fun c ↦ weightedAvgLp pc r E (F j c) x) ^ (pc / (d : ℝ))) ^
              (1 / 2 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              mul_comm (1 / 2 : ℝ)]
    calc ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ weightedAvgLp q r E (F j c) x) ^ (pc / (d : ℝ))
        ≤ ∏ j : Fin d,
            ((finsetL2Norm (S j) (fun c ↦ weightedAvgLp 2 r E (F j c) x) ^ (pc / (d : ℝ))) ^
              (1 / 2 : ℝ) *
            (finsetL2Norm (S j) (fun c ↦ weightedAvgLp pc r E (F j c) x) ^ (pc / (d : ℝ))) ^
              (1 / 2 : ℝ)) := Finset.prod_le_prod fun j _ ↦ hj j
      _ = (∏ j : Fin d, (finsetL2Norm (S j) (fun c ↦ weightedAvgLp 2 r E (F j c) x) ^
              (pc / (d : ℝ))) ^ (1 / 2 : ℝ)) *
          (∏ j : Fin d, (finsetL2Norm (S j) (fun c ↦ weightedAvgLp pc r E (F j c) x) ^
              (pc / (d : ℝ))) ^ (1 / 2 : ℝ)) := Finset.prod_mul_distrib
      _ = g2 x * gpc x := by
          dsimp only [g2, gpc]
          rw [ennreal_finset_prod_rpow Finset.univ _ (by positivity),
            ennreal_finset_prod_rpow Finset.univ _ (by positivity)]
  have hmeas_l2 : ∀ (q' : ℝ) (j : Fin d),
      Measurable fun x ↦ finsetL2Norm (S j) (fun c ↦ weightedAvgLp q' r E (F j c) x) := by
    intro q' j
    simp_rw [finsetL2Norm_def]
    refine (Finset.measurable_sum (S j) fun c hc ↦ ?_).pow_const (1 / 2 : ℝ)
    exact (measurable_weightedAvgLp hr (hF j c hc)).pow_const 2
  have hm2 : AEMeasurable g2 volume :=
    ((Finset.measurable_prod Finset.univ fun j _ ↦
      (hmeas_l2 2 j).pow_const _).pow_const _).aemeasurable
  have hmpc : AEMeasurable gpc volume :=
    ((Finset.measurable_prod Finset.univ fun j _ ↦
      (hmeas_l2 pc j).pow_const _).pow_const _).aemeasurable
  have hconj : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hm2 hmpc
  have hsq2 : ∀ x, g2 x ^ (2 : ℝ) =
      ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ weightedAvgLp 2 r E (F j c) x) ^ (pc / (d : ℝ)) :=
    fun x ↦ by dsimp only [g2]; rw [← ENNReal.rpow_mul]; norm_num
  have hsqpc : ∀ x, gpc x ^ (2 : ℝ) =
      ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ weightedAvgLp pc r E (F j c) x) ^ (pc / (d : ℝ)) :=
    fun x ↦ by dsimp only [gpc]; rw [← ENNReal.rpow_mul]; norm_num
  simp_rw [hsq2, hsqpc] at hcs
  unfold multilinearAvgNorm
  calc (∫⁻ x, ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ weightedAvgLp q r E (F j c) x) ^
          (pc / (d : ℝ))) ^ (1 / pc)
      ≤ (∫⁻ x, g2 x * gpc x) ^ (1 / pc) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ ≤ ((∫⁻ x, ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ weightedAvgLp 2 r E (F j c) x) ^
            (pc / (d : ℝ))) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ weightedAvgLp pc r E (F j c) x) ^
            (pc / (d : ℝ))) ^ (1 / 2 : ℝ)) ^ (1 / pc) :=
        ENNReal.rpow_le_rpow hcs (by positivity)
    _ = ((∫⁻ x, ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ weightedAvgLp 2 r E (F j c) x) ^
            (pc / (d : ℝ))) ^ (1 / pc)) ^ (1 / 2 : ℝ) *
        ((∫⁻ x, ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ weightedAvgLp pc r E (F j c) x) ^
            (pc / (d : ℝ))) ^ (1 / pc)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_comm (1 / 2 : ℝ)]

/-- Factor-2 bound via $d$-fold Hölder and Minkowski (`lintegral_finsetL2Norm_weightedAvgLp_le`):
bounds `multilinearAvgNorm (paraboloidCriticalReal d) r E S F` by the geometric mean of global
$\ell^2 L^{p_c}$ norms. -/
lemma multilinearAvgNorm_pc_le {d : ℕ} (hd : 2 ≤ d) {r E : ℝ} (hr : 0 < r)
    (S : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (F : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hF : ∀ j, ∀ c ∈ S j, Measurable (F j c)) :
    multilinearAvgNorm (paraboloidCriticalReal d) r E S F ≤
      polyWeightMass d E ^ (1 / paraboloidCriticalReal d) *
        ∏ j : Fin d, finsetL2Norm (S j)
          (fun c ↦ eLpNorm (F j c) (ENNReal.ofReal (paraboloidCriticalReal d)) volume) ^
            (1 / (d : ℝ)) := by
  set pc : ℝ := paraboloidCriticalReal d
  have hpc_ge2 : 2 ≤ pc := (paraboloidCriticalReal_gt_two hd).le
  have hpc0 : 0 < pc := by linarith
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  have hmeas_j : ∀ j : Fin d,
      AEMeasurable (fun x ↦ finsetL2Norm (S j) (fun c ↦ weightedAvgLp pc r E (F j c) x) ^
        (pc / (d : ℝ))) volume := fun j ↦ by
    have hm : Measurable fun x ↦ finsetL2Norm (S j) (fun c ↦ weightedAvgLp pc r E (F j c) x) := by
      simp_rw [finsetL2Norm_def]
      refine (Finset.measurable_sum (S j) fun c hc ↦ ?_).pow_const (1 / 2 : ℝ)
      exact (measurable_weightedAvgLp hr (hF j c hc)).pow_const 2
    exact (hm.pow_const _).aemeasurable
  have hhold := lintegral_prod_le_prod_lintegral volume hd0
    (fun j x ↦ finsetL2Norm (S j) (fun c ↦ weightedAvgLp pc r E (F j c) x) ^ (pc / (d : ℝ)))
    hmeas_j
  unfold multilinearAvgNorm
  calc (∫⁻ x, ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ weightedAvgLp pc r E (F j c) x) ^
          (pc / (d : ℝ))) ^ (1 / pc)
      ≤ (∏ j : Fin d, (∫⁻ x, (finsetL2Norm (S j)
            (fun c ↦ weightedAvgLp pc r E (F j c) x) ^ (pc / (d : ℝ))) ^ (d : ℝ)) ^
            (1 / (d : ℝ))) ^ (1 / pc) :=
        ENNReal.rpow_le_rpow hhold (by positivity)
    _ = ∏ j : Fin d, ((∫⁻ x, finsetL2Norm (S j)
            (fun c ↦ weightedAvgLp pc r E (F j c) x) ^ pc) ^ (1 / pc)) ^ (1 / (d : ℝ)) := by
        rw [ennreal_finset_prod_rpow Finset.univ _ (by positivity)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm (1 / (d : ℝ))]
        congr 1
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.rpow_mul, div_mul_cancel₀ pc hd_pos.ne']
    _ ≤ ∏ j : Fin d, (polyWeightMass d E ^ (1 / pc) *
            finsetL2Norm (S j) (fun c ↦ eLpNorm (F j c) (ENNReal.ofReal pc) volume)) ^
            (1 / (d : ℝ)) := by
        refine Finset.prod_le_prod fun j _ ↦ ?_
        exact ENNReal.rpow_le_rpow
          (lintegral_finsetL2Norm_weightedAvgLp_le hpc_ge2 hr (S j) (hF j)) (by positivity)
    _ = (∏ _j : Fin d, (polyWeightMass d E ^ (1 / pc)) ^ (1 / (d : ℝ))) *
          ∏ j : Fin d, finsetL2Norm (S j)
            (fun c ↦ eLpNorm (F j c) (ENNReal.ofReal pc) volume) ^ (1 / (d : ℝ)) := by
        have hdn : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hdn]
        exact Finset.prod_mul_distrib
    _ = polyWeightMass d E ^ (1 / pc) *
          ∏ j : Fin d, finsetL2Norm (S j)
            (fun c ↦ eLpNorm (F j c) (ENNReal.ofReal pc) volume) ^ (1 / (d : ℝ)) := by
        congr 1
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul, one_div_mul_cancel hd_pos.ne', ENNReal.rpow_one]

end MultilinearAvgNorm

section GlobalBallInflation

/-- **Local ball inflation on $\overline{B}(x_0, r^2)$** via dyadic pigeonholing,
`weightedAvgLp_le_tube_sum`, and `multilinearKakeya_euclid_radius`. -/
theorem localBallInflation {d : ℕ} (hd : 2 ≤ d) {ν ε E' Kcard : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) (hE' : (d : ℝ) < E') (hKcard : 0 < Kcard) :
    ∃ C > (0 : ℝ), ∀ {r : ℝ}, 1 ≤ r →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d))
        (S : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1)))),
        (∀ j, ∀ c ∈ S j, ‖c‖ ≤ 1) →
        (∀ j, ((S j).card : ℝ) ≤ Kcard * r ^ ((d : ℝ) - 1)) →
        (∀ f : Fin d → EuclideanSpace ℝ (Fin (d - 1)), (∀ j, f j ∈ S j) →
          ν ≤ |(dirMatrix (fun j ↦ paraboloidNormal (f j))).det|) →
        ∀ (F : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          (∀ j, ∀ c ∈ S j,
            tsupport ((𝓕 (F j c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
                EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c (r ^ (-(2 : ℝ)))) →
          ∫⁻ x in Metric.closedBall x₀ (r * r),
              ∏ j : Fin d,
                finsetL2Norm (S j)
                  (fun c ↦ weightedAvgLp (paraboloidInflationExp d) r (E' + 2 * (d : ℝ) + 2)
                    (F j c) x) ^ (paraboloidCriticalReal d / (d : ℝ)) ≤
            ENNReal.ofReal (C * r ^ (2 * (d : ℝ) + ε)) *
              ∏ j : Fin d,
                finsetL2Norm (S j)
                  (fun c ↦ weightedAvgLp (paraboloidInflationExp d) (r * r) E' (F j c) x₀) ^
                    (paraboloidCriticalReal d / (d : ℝ)) := by
  classical
  have hd0 : 0 < d := by omega
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set pc : ℝ := paraboloidCriticalReal d
  set q : ℝ := paraboloidInflationExp d
  have hpc_gt2 : 2 < pc := paraboloidCriticalReal_gt_two hd
  have hq_gt2 : 2 < q := paraboloidInflationExp_gt_two hd
  have hpc0 : 0 < pc := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hE'_nn : 0 ≤ E' := by linarith
  let Ehi : ℝ := E' + 2 * (d : ℝ) + 2
  have hE_le : E' ≤ Ehi := by dsimp only [Ehi]; linarith
  -- Gather all external constants once (independent of r, x₀, S, F).
  obtain ⟨Ctube, hCtube_pos, htube⟩ := weightedAvgLp_le_tube_sum hd hq1 hE'
  obtain ⟨Cmk, hCmk_pos, hmk⟩ := multilinearKakeya_euclid_radius hd hν (half_pos hε)
  let α : ℝ := ε / (4 * (d : ℝ) ^ 2 * (pc / 2 + (d : ℝ)))
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  obtain ⟨Clog, hClog_pos, hlog⟩ := exists_pow_two_ge_with_poly_log hα_pos
  let B1 : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hB1_pos : 0 < B1 :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hB1_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = ENNReal.ofReal B1 :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  let Cinsig : ℝ := B1 * (2 : ℝ) ^ (E' * pc / q)
  have hCinsig_pos : 0 < Cinsig := by positivity
  let Cdyad : ℝ := Cmk * (Ctube * (2 : ℝ) ^ q) ^ ((d : ℝ) / ((d : ℝ) - 1))
  have hCdyad_pos : 0 < Cdyad := by positivity
  let Cterm : ℝ := max Cinsig Cdyad
  have hCterm_pos : 0 < Cterm := lt_of_lt_of_le hCinsig_pos (le_max_left _ _)
  let Cpow : ℝ := (Clog * (Kcard + 1) ^ (((d : ℝ) / 2) * α)) ^ (pc / 2 + (d : ℝ))
  have hCpow_pos : 0 < Cpow := by positivity
  let C : ℝ := Cpow * Cterm
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {r} hr x₀ S hSc hScard hdet F hF ↦ ?_⟩
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hr2_pos : 0 < r * r := by positivity
  let aBig : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → ℝ≥0∞ := fun j c ↦
    weightedAvgLp q (r * r) E' (F j c) x₀
  let aSmall : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun j c x ↦ weightedAvgLp q r Ehi (F j c) x
  let M : Fin d → ℝ≥0∞ := fun j ↦ (S j).sup (aBig j)
  -- Degenerate case: if some `M j₀ = 0`, the entire LHS vanishes on `closedBall x₀ (r * r)`.
  by_cases hzero : ∃ j₀ : Fin d, M j₀ = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have hlhs0 : ∫⁻ x in Metric.closedBall x₀ (r * r),
        ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ)) = 0 := by
      refine setLIntegral_eq_zero measurableSet_closedBall fun x hx ↦ ?_
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      have hL20 : finsetL2Norm (S j₀) (fun c ↦ aSmall j₀ c x) = 0 := by
        rw [finsetL2Norm_eq_zero_iff]
        intro c hc
        have hbig0 : aBig j₀ c = 0 :=
          le_antisymm ((Finset.le_sup (f := aBig j₀) hc).trans hj₀.le) bot_le
        have htriv := weightedAvgLp_ball_trivial_le hq0 hr hE'_nn hE_le (F j₀ c) hx
        have hle0 : aSmall j₀ c x ≤ 0 := by
          calc aSmall j₀ c x
              ≤ ENNReal.ofReal (2 ^ (E' / q) * r ^ ((d : ℝ) / q)) * aBig j₀ c := htriv
            _ = 0 := by rw [hbig0, mul_zero]
        exact le_antisymm hle0 bot_le
      rw [hL20, ENNReal.zero_rpow_of_pos (by positivity)]
    rw [hlhs0]
    exact bot_le
  -- Non-degenerate case: `0 < M j < ∞` for all `j : Fin d`.
  have hM_pos : ∀ j : Fin d, 0 < M j := fun j ↦
    pos_iff_ne_zero.mpr fun h0 ↦ hzero ⟨j, h0⟩
  have hM_ne_top : ∀ j : Fin d, M j ≠ (∞ : ℝ≥0∞) := fun j ↦ by
    dsimp only [M]
    rw [ne_eq, Finset.sup_eq_top_iff]
    push Not
    exact fun c _ ↦ weightedAvgLp_schwartz_ne_top hq0 hr2_pos hE' (F j c) x₀
  let MR : Fin d → ℝ := fun j ↦ (M j).toReal
  have hMR_pos : ∀ j, 0 < MR j := fun j ↦ ENNReal.toReal_pos (hM_pos j).ne' (hM_ne_top j)
  have hMR_eq : ∀ j, ENNReal.ofReal (MR j) = M j := fun j ↦ ENNReal.ofReal_toReal (hM_ne_top j)
  -- Choose dyadic depth `N ≥ 1` so `2 ^ N ≥ (Kcard + 1)^{d/2} * r^{2 d^2}`.
  let R : ℝ := (Kcard + 1) ^ ((d : ℝ) / 2) * r ^ (2 * (d : ℝ) ^ 2)
  have hR_ge1 : 1 ≤ R := by
    have h1 : (1 : ℝ) ≤ (Kcard + 1) ^ ((d : ℝ) / 2) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have h2 : (1 : ℝ) ≤ r ^ (2 * (d : ℝ) ^ 2) := Real.one_le_rpow hr (by positivity)
    dsimp only [R]; nlinarith
  obtain ⟨N, hN1, hR_le_2N, hN_poly⟩ := hlog R hR_ge1
  -- Define `N + 1` subsets of `S j`: index `0` is insignificant, `k + 1` is dyadic band `k`.
  let sub : Fin d → Fin (N + 1) → Finset (EuclideanSpace ℝ (Fin (d - 1))) := fun j t ↦
    if t.val = 0 then
      (S j).filter fun c ↦ aBig j c < ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ)) * MR j)
    else
      (S j).filter fun c ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-(((t.val - 1 : ℕ) : ℝ) + 1)) * MR j) ≤ aBig j c ∧
        aBig j c ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((t.val - 1 : ℕ) : ℝ)) * MR j)
  have hsub_subset : ∀ j t, sub j t ⊆ S j := fun j t ↦ by
    dsimp only [sub]; split_ifs <;> exact Finset.filter_subset _ _
  have hcover : ∀ j, ∀ c ∈ S j, ∃ t : Fin (N + 1), c ∈ sub j t := fun j c hc ↦ by
    by_cases hlt : aBig j c < ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ)) * MR j)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      dsimp only [sub]
      rw [ite_eq_left rfl]
      exact Finset.mem_filter.mpr ⟨hc, hlt⟩
    · have hge : ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ)) * MR j) ≤ aBig j c := le_of_not_gt hlt
      have hle : aBig j c ≤ M j := Finset.le_sup (f := aBig j) hc
      have hc_ne : aBig j c ≠ (∞ : ℝ≥0∞) := ne_top_of_le_ne_top (hM_ne_top j) hle
      have hx_lo : (2 : ℝ) ^ (-(N : ℝ)) * MR j ≤ (aBig j c).toReal := by
        have := ENNReal.toReal_mono hc_ne hge
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hx_hi : (aBig j c).toReal ≤ MR j := ENNReal.toReal_mono (hM_ne_top j) hle
      obtain ⟨k, hk1, hk2⟩ := exists_dyadic_band hN1 (hMR_pos j) hx_lo hx_hi
      refine ⟨⟨k.val + 1, by omega⟩, ?_⟩
      dsimp only [sub]
      rw [ite_eq_right (by simp)]
      refine Finset.mem_filter.mpr ⟨hc, ?_, ?_⟩
      · have h1 : ENNReal.ofReal ((2 : ℝ) ^ (-((k.val : ℝ) + 1)) * MR j) ≤
            ENNReal.ofReal (aBig j c).toReal := ENNReal.ofReal_le_ofReal hk1
        simpa [ENNReal.ofReal_toReal hc_ne] using h1
      · have h2 : ENNReal.ofReal (aBig j c).toReal ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-(k.val : ℝ)) * MR j) := ENNReal.ofReal_le_ofReal hk2
        simpa [ENNReal.ofReal_toReal hc_ne] using h2
  -- Pointwise expansion of the product over `τ : Fin d → Fin (N + 1)`.
  have hpt_expand : ∀ x : EuclideanSpace ℝ (Fin d),
      ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ)) ≤
        (((N + 1 : ℕ) : ℝ≥0∞) ^ (pc / 2)) *
          ∑ τ : Fin d → Fin (N + 1),
            ∏ j : Fin d, finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ)) := by
    intro x
    have hj_sum : ∀ j : Fin d,
        finsetL2Norm (S j) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ)) ≤
          (((N + 1 : ℕ) : ℝ≥0∞) ^ (pc / (2 * (d : ℝ)))) *
            ∑ t : Fin (N + 1),
              finsetL2Norm (sub j t) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ)) := fun j ↦ by
      have hsq_le : ∑ c ∈ S j, aSmall j c x ^ 2 ≤
          ∑ t : Fin (N + 1), ∑ c ∈ sub j t, aSmall j c x ^ 2 := by
        calc ∑ c ∈ S j, aSmall j c x ^ 2
            ≤ ∑ c ∈ Finset.univ.biUnion (sub j), aSmall j c x ^ 2 := by
              refine Finset.sum_le_sum_of_subset fun c hc ↦ ?_
              obtain ⟨t, ht⟩ := hcover j c hc
              exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ht⟩
          _ ≤ ∑ t : Fin (N + 1), ∑ c ∈ sub j t, aSmall j c x ^ 2 :=
              finset_sum_biUnion_le Finset.univ (sub j) _
      have hpow_l2 : ∀ s' : Finset (EuclideanSpace ℝ (Fin (d - 1))),
          finsetL2Norm s' (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ)) =
            (∑ c ∈ s', aSmall j c x ^ 2) ^ (pc / (2 * (d : ℝ))) := fun s' ↦ by
        rw [finsetL2Norm_def, ← ENNReal.rpow_mul]
        congr 1; ring
      rw [hpow_l2 (S j)]
      simp_rw [hpow_l2]
      calc (∑ c ∈ S j, aSmall j c x ^ 2) ^ (pc / (2 * (d : ℝ)))
          ≤ (∑ t : Fin (N + 1), ∑ c ∈ sub j t, aSmall j c x ^ 2) ^ (pc / (2 * (d : ℝ))) :=
            ENNReal.rpow_le_rpow hsq_le (by positivity)
        _ ≤ (((Finset.univ : Finset (Fin (N + 1))).card : ℝ≥0∞) ^ (pc / (2 * (d : ℝ)))) *
              ∑ t : Fin (N + 1),
                (∑ c ∈ sub j t, aSmall j c x ^ 2) ^ (pc / (2 * (d : ℝ))) :=
            finset_sum_rpow_le_card_rpow_mul_sum Finset.univ _ (by positivity)
        _ = (((N + 1 : ℕ) : ℝ≥0∞) ^ (pc / (2 * (d : ℝ)))) *
              ∑ t : Fin (N + 1),
                (∑ c ∈ sub j t, aSmall j c x ^ 2) ^ (pc / (2 * (d : ℝ))) := by
            simp [Finset.card_univ, Fintype.card_fin]
    calc ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ))
        ≤ ∏ j : Fin d,
            ((((N + 1 : ℕ) : ℝ≥0∞) ^ (pc / (2 * (d : ℝ)))) *
              ∑ t : Fin (N + 1),
                finsetL2Norm (sub j t) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ))) :=
          Finset.prod_le_prod fun j _ ↦ hj_sum j
      _ = (∏ _j : Fin d, (((N + 1 : ℕ) : ℝ≥0∞) ^ (pc / (2 * (d : ℝ))))) *
            ∏ j : Fin d, ∑ t : Fin (N + 1),
              finsetL2Norm (sub j t) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ)) :=
          Finset.prod_mul_distrib
      _ = (((N + 1 : ℕ) : ℝ≥0∞) ^ (pc / 2)) *
            ∑ τ : Fin d → Fin (N + 1),
              ∏ j : Fin d, finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul,
            show (pc / (2 * (d : ℝ))) * (d : ℝ) = pc / 2 by
              field_simp [(Nat.cast_pos.mpr hd0).ne'],
            Fintype.prod_sum]
  -- Bound each tuple `τ : Fin d → Fin (N + 1)` by `Cterm * r ^ (2 * d + ε / 2) * RHS_prod`.
  have hterm_bd : ∀ τ : Fin d → Fin (N + 1),
      ∫⁻ x in Metric.closedBall x₀ (r * r),
          ∏ j : Fin d, finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ)) ≤
        ENNReal.ofReal (Cterm * r ^ (2 * (d : ℝ) + ε / 2)) *
          ∏ j : Fin d, finsetL2Norm (S j) (aBig j) ^ (pc / (d : ℝ)) := by
    intro τ
    by_cases hinsig : ∃ j₀ : Fin d, (τ j₀).val = 0
    · -- Case A: At least one coordinate `j₀` is insignificant.
      obtain ⟨j₀, hj₀⟩ := hinsig
      have hcard_le_enn : ∀ j : Fin d,
          ((sub j (τ j)).card : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal ((Kcard + 1) ^ (1 / 2 : ℝ) * r ^ (((d : ℝ) - 1) / 2)) := fun j ↦ by
        have hc1 : ((sub j (τ j)).card : ℝ) ≤ (Kcard + 1) * r ^ ((d : ℝ) - 1) := by
          have hs1 : ((sub j (τ j)).card : ℝ) ≤ ((S j).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card (hsub_subset j (τ j)))
          have hs2 := hScard j
          have hr_nn : 0 ≤ r ^ ((d : ℝ) - 1) := by positivity
          nlinarith
        rw [← ENNReal.ofReal_natCast,
          ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ((sub j (τ j)).card : ℝ) ^ (1 / 2 : ℝ)
            ≤ ((Kcard + 1) * r ^ ((d : ℝ) - 1)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hc1 (by positivity)
          _ = (Kcard + 1) ^ (1 / 2 : ℝ) * r ^ (((d : ℝ) - 1) / 2) := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr_pos.le,
                mul_one_div]
      have hfac_le : ∀ x ∈ Metric.closedBall x₀ (r * r), ∀ j : Fin d,
          finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ≤
            ENNReal.ofReal (2 ^ (E' / q) * (Kcard + 1) ^ (1 / 2 : ℝ) * r ^ (2 * (d : ℝ))) *
              (if j = j₀ then ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ))) else 1) * M j := by
        intro x hx j
        have hdom : ∀ c ∈ sub j (τ j),
            aSmall j c x ≤
              ENNReal.ofReal (2 ^ (E' / q) * r ^ ((d : ℝ) / q)) *
                ((if j = j₀ then ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ))) else 1) * M j) := by
          intro c hc
          have htriv := weightedAvgLp_ball_trivial_le hq0 hr hE'_nn hE_le (F j c) hx
          refine htriv.trans ?_
          gcongr
          split_ifs with heq
          · subst heq
            have hmem : c ∈ (S j).filter fun c ↦
                aBig j c < ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ)) * MR j) := by
              dsimp only [sub] at hc
              rwa [ite_eq_left hj₀] at hc
            have hlt := (Finset.mem_filter.mp hmem).2
            rw [ENNReal.ofReal_mul (by positivity), hMR_eq j] at hlt
            exact hlt.le
          · rw [one_mul]
            exact Finset.le_sup (f := aBig j) (hsub_subset j (τ j) hc)
        have h1 : finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ≤
            ((sub j (τ j)).card : ℝ≥0∞) ^ (1 / 2 : ℝ) *
              (ENNReal.ofReal (2 ^ (E' / q) * r ^ ((d : ℝ) / q)) *
                ((if j = j₀ then ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ))) else 1) * M j)) := by
          calc finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x)
              ≤ finsetL2Norm (sub j (τ j)) (fun _ ↦
                  ENNReal.ofReal (2 ^ (E' / q) * r ^ ((d : ℝ) / q)) *
                    ((if j = j₀ then ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ))) else 1) * M j)) :=
                finsetL2Norm_mono hdom
            _ = _ := finsetL2Norm_const _ _
        have hr_exp : (d : ℝ) / q + ((d : ℝ) - 1) / 2 ≤ 2 * (d : ℝ) := by
          have hdq : (d : ℝ) / q ≤ (d : ℝ) := div_le_self (by positivity) hq1
          linarith
        calc finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x)
            ≤ ENNReal.ofReal ((Kcard + 1) ^ (1 / 2 : ℝ) * r ^ (((d : ℝ) - 1) / 2)) *
                (ENNReal.ofReal (2 ^ (E' / q) * r ^ ((d : ℝ) / q)) *
                  ((if j = j₀ then ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ))) else 1) * M j)) :=
              h1.trans (mul_le_mul_left (hcard_le_enn j) _)
          _ ≤ ENNReal.ofReal (2 ^ (E' / q) * (Kcard + 1) ^ (1 / 2 : ℝ) * r ^ (2 * (d : ℝ))) *
                (if j = j₀ then ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ))) else 1) * M j := by
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              refine mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
              calc (Kcard + 1) ^ (1 / 2 : ℝ) * r ^ (((d : ℝ) - 1) / 2) *
                      (2 ^ (E' / q) * r ^ ((d : ℝ) / q))
                  = 2 ^ (E' / q) * (Kcard + 1) ^ (1 / 2 : ℝ) *
                      r ^ ((d : ℝ) / q + ((d : ℝ) - 1) / 2) := by
                    rw [Real.rpow_add hr_pos]; ring
                _ ≤ 2 ^ (E' / q) * (Kcard + 1) ^ (1 / 2 : ℝ) * r ^ (2 * (d : ℝ)) := by
                    gcongr
      have hprod_pt : ∀ x ∈ Metric.closedBall x₀ (r * r),
          ∏ j : Fin d, finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ)) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (E' * pc / q)) *
              ∏ j : Fin d, finsetL2Norm (S j) (aBig j) ^ (pc / (d : ℝ)) := by
        intro x hx
        have hM_le_L2 : ∀ j : Fin d, M j ≤ finsetL2Norm (S j) (aBig j) := fun j ↦ by
          dsimp only [M]
          exact Finset.sup_le fun c hc ↦ le_finsetL2Norm hc
        have hprod1 : ∏ j : Fin d, finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ≤
            ENNReal.ofReal (2 ^ (E' * (d : ℝ) / q)) * ∏ j : Fin d, M j := by
          have h1 : ∏ j : Fin d, finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ≤
              (∏ _j : Fin d, ENNReal.ofReal
                (2 ^ (E' / q) * (Kcard + 1) ^ (1 / 2 : ℝ) * r ^ (2 * (d : ℝ)))) *
              (∏ j : Fin d, (if j = j₀ then ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ))) else 1)) *
              (∏ j : Fin d, M j) := by
            calc ∏ j : Fin d, finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x)
                ≤ ∏ j : Fin d,
                    (ENNReal.ofReal
                      (2 ^ (E' / q) * (Kcard + 1) ^ (1 / 2 : ℝ) * r ^ (2 * (d : ℝ))) *
                      (if j = j₀ then ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ))) else 1) * M j) :=
                  Finset.prod_le_prod fun j _ ↦ hfac_le x hx j
              _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          have hif : ∏ j : Fin d, (if j = j₀ then ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ))) else 1) =
              ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ))) := by
            rw [Finset.prod_ite_eq' Finset.univ j₀]
            simp
          have hconst : ∏ _j : Fin d, ENNReal.ofReal
                (2 ^ (E' / q) * (Kcard + 1) ^ (1 / 2 : ℝ) * r ^ (2 * (d : ℝ))) =
              ENNReal.ofReal (2 ^ (E' * (d : ℝ) / q) * R) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← ENNReal.ofReal_pow (by positivity)]
            congr 1
            rw [mul_pow, mul_pow, ← Real.rpow_natCast _ d, ← Real.rpow_natCast _ d,
              ← Real.rpow_natCast _ d, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul hr_pos.le]
            dsimp only [R]
            rw [mul_assoc]
            congr 1
            · congr 1; ring
            · congr 1
              · congr 1; ring
              · congr 1; ring
          rw [hif, hconst, ← ENNReal.ofReal_mul (by positivity)] at h1
          refine h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
          have hR2 : R * (2 : ℝ) ^ (-(N : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← div_eq_mul_inv,
              div_le_one (by positivity)]
            exact hR_le_2N
          calc 2 ^ (E' * (d : ℝ) / q) * R * 2 ^ (-(N : ℝ))
              = 2 ^ (E' * (d : ℝ) / q) * (R * 2 ^ (-(N : ℝ))) := by ring
            _ ≤ 2 ^ (E' * (d : ℝ) / q) * 1 := by gcongr
            _ = 2 ^ (E' * (d : ℝ) / q) := mul_one _
        calc ∏ j : Fin d, finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ))
            = (∏ j : Fin d, finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x)) ^
                (pc / (d : ℝ)) :=
              (ennreal_finset_prod_rpow Finset.univ _ (by positivity)).symm
          _ ≤ (ENNReal.ofReal (2 ^ (E' * (d : ℝ) / q)) * ∏ j : Fin d, M j) ^ (pc / (d : ℝ)) :=
              ENNReal.rpow_le_rpow hprod1 (by positivity)
          _ = ENNReal.ofReal (2 ^ (E' * (d : ℝ) / q)) ^ (pc / (d : ℝ)) *
                ∏ j : Fin d, M j ^ (pc / (d : ℝ)) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ennreal_finset_prod_rpow Finset.univ _ (by positivity)]
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (E' * pc / q)) *
                ∏ j : Fin d, finsetL2Norm (S j) (aBig j) ^ (pc / (d : ℝ)) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                ← Real.rpow_mul (by norm_num),
                show E' * (d : ℝ) / q * (pc / (d : ℝ)) = E' * pc / q by
                  field_simp [(Nat.cast_pos.mpr hd0).ne', hq0.ne']]
              gcongr with j _
              exact hM_le_L2 j
      have hvol : volume (Metric.closedBall x₀ (r * r)) =
          ENNReal.ofReal (B1 * r ^ (2 * (d : ℝ))) := by
        rw [Measure.addHaar_closedBall volume x₀ hr2_pos.le, finrank_euclideanSpace_fin,
          hB1_eq, ← ENNReal.ofReal_mul (by positivity), mul_comm B1]
        congr 1
        rw [← Real.rpow_natCast (r * r) d, ← sq, ← Real.rpow_natCast r 2,
          ← Real.rpow_mul hr_pos.le]
        push_cast; rfl
      calc ∫⁻ x in Metric.closedBall x₀ (r * r),
              ∏ j : Fin d, finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ))
          ≤ ∫⁻ _x in Metric.closedBall x₀ (r * r),
              ENNReal.ofReal ((2 : ℝ) ^ (E' * pc / q)) *
                ∏ j : Fin d, finsetL2Norm (S j) (aBig j) ^ (pc / (d : ℝ)) :=
            setLIntegral_mono' measurableSet_closedBall hprod_pt
        _ = volume (Metric.closedBall x₀ (r * r)) *
              (ENNReal.ofReal ((2 : ℝ) ^ (E' * pc / q)) *
                ∏ j : Fin d, finsetL2Norm (S j) (aBig j) ^ (pc / (d : ℝ))) := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ENNReal.ofReal (Cterm * r ^ (2 * (d : ℝ) + ε / 2)) *
              ∏ j : Fin d, finsetL2Norm (S j) (aBig j) ^ (pc / (d : ℝ)) := by
            rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            have hr_eps : r ^ (2 * (d : ℝ)) ≤ r ^ (2 * (d : ℝ) + ε / 2) :=
              Real.rpow_le_rpow_of_exponent_le hr (by linarith)
            calc B1 * r ^ (2 * (d : ℝ)) * (2 : ℝ) ^ (E' * pc / q)
                = Cinsig * r ^ (2 * (d : ℝ)) := by dsimp only [Cinsig]; ring
              _ ≤ Cterm * r ^ (2 * (d : ℝ) + ε / 2) := by
                  gcongr; exact le_max_left _ _
    · -- Case B: Every coordinate `j` is a significant dyadic band `k j`.
      push Not at hinsig
      -- Extract tube majorization for each `(j, c)` with `c ∈ sub j (τ j)`.
      have htube_all : ∀ (j : Fin d) (c : EuclideanSpace ℝ (Fin (d - 1))),
          ∃ (Q : Finset (Fin (d - 1) → ℤ))
            (a : (Fin (d - 1) → ℤ) → EuclideanSpace ℝ (Fin d))
            (w : (Fin (d - 1) → ℤ) → ℝ≥0∞),
            (c ∈ sub j (τ j) →
              (∀ y ∈ Metric.closedBall x₀ (r * r),
                aSmall j c y ^ q ≤
                  ∑ m ∈ Q, w m *
                    (euclidTube (a m) (paraboloidNormal c) r).indicator 1 y) ∧
              ∑ m ∈ Q, w m ≤ ENNReal.ofReal (Ctube * r ^ ((d : ℝ) - 1)) * aBig j c ^ q) := by
        intro j c
        by_cases hc : c ∈ sub j (τ j)
        · obtain ⟨Q, a, w, hpt_t, hsum_t⟩ :=
            htube hr x₀ c (hSc j c (hsub_subset j (τ j) hc)) (F j c)
              (hF j c (hsub_subset j (τ j) hc))
          exact ⟨Q, a, w, fun _ ↦ ⟨hpt_t, hsum_t⟩⟩
        · exact ⟨∅, fun _ ↦ 0, fun _ ↦ 0, fun h ↦ absurd h hc⟩
      choose Q a w hQaw using htube_all
      -- Pair index `ι := EuclideanSpace ℝ (Fin (d - 1)) × (Fin (d - 1) → ℤ)` for Kakeya.
      let idx : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1)) × (Fin (d - 1) → ℤ)) :=
        fun j ↦ (sub j (τ j)).biUnion fun c ↦ (Q j c).image fun m ↦ (c, m)
      let aPair : Fin d → (EuclideanSpace ℝ (Fin (d - 1)) × (Fin (d - 1) → ℤ)) →
          EuclideanSpace ℝ (Fin d) := fun j p ↦ a j p.1 p.2
      let vPair : Fin d → (EuclideanSpace ℝ (Fin (d - 1)) × (Fin (d - 1) → ℤ)) →
          EuclideanSpace ℝ (Fin d) := fun _ p ↦ paraboloidNormal p.1
      let wPair : Fin d → (EuclideanSpace ℝ (Fin (d - 1)) × (Fin (d - 1) → ℤ)) → ℝ≥0∞ :=
        fun j p ↦ w j p.1 p.2
      have hidx_sum : ∀ (j : Fin d)
          (g : EuclideanSpace ℝ (Fin (d - 1)) × (Fin (d - 1) → ℤ) → ℝ≥0∞),
          ∑ p ∈ idx j, g p = ∑ c ∈ sub j (τ j), ∑ m ∈ Q j c, g (c, m) := fun j g ↦ by
        dsimp only [idx]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ (Prod.mk.inj h).2)]
        · intro c₁ _ c₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨m₂, _, h2⟩ := Finset.mem_image.mp hp2
          exact hne (Prod.mk.inj h2).1.symm
      -- Apply `finsetL2Norm_le_card_rpow_mul_lq` then tube majorization on `closedBall x₀ (r * r)`.
      have hpt_kak : ∀ x ∈ Metric.closedBall x₀ (r * r),
          ∏ j : Fin d, finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ)) ≤
            (∏ j : Fin d,
              (((sub j (τ j)).card : ℝ≥0∞) ^ ((1 / 2 - 1 / q) * (pc / (d : ℝ))))) *
            ∏ j : Fin d,
              (∑ p ∈ idx j, wPair j p *
                (euclidTube (aPair j p) (vPair j p) r).indicator 1 x) ^
                  (1 / ((d : ℝ) - 1)) := by
        intro x hx
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod fun j _ ↦ ?_
        have h1 := finsetL2Norm_le_card_rpow_mul_lq (sub j (τ j)) (fun c ↦ aSmall j c x) hq_gt2.le
        have hexp_eq : (1 / q) * (pc / (d : ℝ)) = 1 / ((d : ℝ) - 1) := by
          have hdiv := paraboloidCriticalReal_div_d hd
          change pc / (d : ℝ) = q / ((d : ℝ) - 1) at hdiv
          rw [hdiv]
          field_simp [hq0.ne', show (d : ℝ) - 1 ≠ 0 by linarith]
        calc finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ))
            ≤ (((sub j (τ j)).card : ℝ≥0∞) ^ (1 / 2 - 1 / q) *
                (∑ c ∈ sub j (τ j), aSmall j c x ^ q) ^ (1 / q)) ^ (pc / (d : ℝ)) :=
              ENNReal.rpow_le_rpow h1 (by positivity)
          _ = (((sub j (τ j)).card : ℝ≥0∞) ^ ((1 / 2 - 1 / q) * (pc / (d : ℝ)))) *
                (∑ c ∈ sub j (τ j), aSmall j c x ^ q) ^ (1 / ((d : ℝ) - 1)) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                ← ENNReal.rpow_mul, hexp_eq]
          _ ≤ (((sub j (τ j)).card : ℝ≥0∞) ^ ((1 / 2 - 1 / q) * (pc / (d : ℝ)))) *
                (∑ p ∈ idx j, wPair j p *
                  (euclidTube (aPair j p) (vPair j p) r).indicator 1 x) ^
                    (1 / ((d : ℝ) - 1)) := by
              refine mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by positivity)) _
              rw [hidx_sum j]
              exact Finset.sum_le_sum fun c hc ↦ (hQaw j c hc).1 x hx
      -- Invoke `multilinearKakeya_euclid_radius` with `S = r` and `ε / 2`.
      have hkak_v : ∀ j, ∀ p ∈ idx j, ‖vPair j p‖ = 1 := fun _ p _ ↦ norm_paraboloidNormal hd0 p.1
      have hkak_det : ∀ f : Fin d → EuclideanSpace ℝ (Fin (d - 1)) × (Fin (d - 1) → ℤ),
          (∀ j, f j ∈ idx j) → ν ≤ |(dirMatrix (fun j ↦ vPair j (f j))).det| := fun f hf ↦ by
        refine hdet (fun j ↦ (f j).1) fun j ↦ ?_
        have hmem := Finset.mem_biUnion.mp (hf j)
        obtain ⟨c, hc, hcm⟩ := hmem
        obtain ⟨m, _, hpair⟩ := Finset.mem_image.mp hcm
        have hfeq : (f j).1 = c := by rw [← hpair]
        rw [hfeq]
        exact hsub_subset j (τ j) hc
      have hkak := hmk r r hr_pos hr x₀ idx aPair vPair wPair hkak_v hkak_det
      -- Bound each factor's weight sum using dyadic comparability on `sub j (τ j)`.
      have hfac_dyad : ∀ j : Fin d,
          (((sub j (τ j)).card : ℝ≥0∞) ^ ((1 / 2 - 1 / q) * (pc / (d : ℝ)))) *
              (∑ p ∈ idx j, wPair j p) ^ (1 / ((d : ℝ) - 1)) ≤
            ENNReal.ofReal ((Ctube * (2 : ℝ) ^ q) ^ (1 / ((d : ℝ) - 1)) * r) *
              finsetL2Norm (S j) (aBig j) ^ (pc / (d : ℝ)) := fun j ↦ by
        let lam : ℝ := (2 : ℝ) ^ (-((((τ j).val - 1 : ℕ) : ℝ) + 1)) * MR j
        have hlam_pos : 0 < lam := mul_pos (Real.rpow_pos_of_pos two_pos _) (hMR_pos j)
        have hband : ∀ c ∈ sub j (τ j),
            ENNReal.ofReal lam ≤ aBig j c ∧ aBig j c ≤ ENNReal.ofReal (2 * lam) := fun c hc ↦ by
          have hmem : c ∈ (S j).filter fun c ↦
              ENNReal.ofReal ((2 : ℝ) ^ (-((((τ j).val - 1 : ℕ) : ℝ) + 1)) * MR j) ≤ aBig j c ∧
              aBig j c ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(((τ j).val - 1 : ℕ) : ℝ)) * MR j) := by
            dsimp only [sub] at hc
            rwa [ite_eq_right (hinsig j)] at hc
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hmem
          refine ⟨h1, h2.trans_eq ?_⟩
          congr 1; dsimp only [lam]
          rw [show -((((τ j).val - 1 : ℕ) : ℝ) + 1) = -(((τ j).val - 1 : ℕ) : ℝ) + (-1) by ring,
            Real.rpow_add two_pos, Real.rpow_neg_one]
          ring
        have hw_sum : ∑ p ∈ idx j, wPair j p ≤
            ENNReal.ofReal (Ctube * (2 : ℝ) ^ q * r ^ ((d : ℝ) - 1)) *
              ((sub j (τ j)).card : ℝ≥0∞) * ENNReal.ofReal lam ^ q := by
          rw [hidx_sum j]
          calc ∑ c ∈ sub j (τ j), ∑ m ∈ Q j c, w j c m
              ≤ ∑ c ∈ sub j (τ j), ENNReal.ofReal (Ctube * r ^ ((d : ℝ) - 1)) * aBig j c ^ q :=
                Finset.sum_le_sum fun c hc ↦ (hQaw j c hc).2
            _ ≤ ∑ _c ∈ sub j (τ j),
                  ENNReal.ofReal (Ctube * r ^ ((d : ℝ) - 1)) * (ENNReal.ofReal (2 * lam)) ^ q := by
                refine Finset.sum_le_sum fun c hc ↦ ?_
                gcongr; exact (hband c hc).2
            _ = ((sub j (τ j)).card : ℝ≥0∞) *
                  (ENNReal.ofReal (Ctube * r ^ ((d : ℝ) - 1)) *
                    (ENNReal.ofReal (2 * lam)) ^ q) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ENNReal.ofReal (Ctube * (2 : ℝ) ^ q * r ^ ((d : ℝ) - 1)) *
                  ((sub j (τ j)).card : ℝ≥0∞) * ENNReal.ofReal lam ^ q := by
                rw [ENNReal.ofReal_mul zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
                  ENNReal.ofReal_rpow_of_nonneg zero_le_two hq0.le]
                have hre : ENNReal.ofReal (Ctube * r ^ ((d : ℝ) - 1)) *
                    ENNReal.ofReal ((2 : ℝ) ^ q) =
                    ENNReal.ofReal (Ctube * (2 : ℝ) ^ q * r ^ ((d : ℝ) - 1)) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
                calc ((sub j (τ j)).card : ℝ≥0∞) *
                        (ENNReal.ofReal (Ctube * r ^ ((d : ℝ) - 1)) *
                          (ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal lam ^ q))
                    = (ENNReal.ofReal (Ctube * r ^ ((d : ℝ) - 1)) *
                          ENNReal.ofReal ((2 : ℝ) ^ q)) *
                        ((sub j (τ j)).card : ℝ≥0∞) * ENNReal.ofReal lam ^ q := by ring
                  _ = _ := by rw [hre]
        have hcard_exp : (1 / 2 - 1 / q) * (pc / (d : ℝ)) + 1 / ((d : ℝ) - 1) =
            pc / (2 * (d : ℝ)) := by
          have hdiv := paraboloidCriticalReal_div_d hd
          change pc / (d : ℝ) = q / ((d : ℝ) - 1) at hdiv
          rw [sub_mul, one_div_mul_eq_div, div_div, mul_comm (d : ℝ) 2]
          have : 1 / q * (pc / (d : ℝ)) = 1 / ((d : ℝ) - 1) := by
            rw [hdiv]; field_simp [hq0.ne', show (d : ℝ) - 1 ≠ 0 by linarith]
          rw [this]; ring
        have hlam_exp : q * (1 / ((d : ℝ) - 1)) = pc / (d : ℝ) := by
          have hdiv := paraboloidCriticalReal_div_d hd
          change pc / (d : ℝ) = q / ((d : ℝ) - 1) at hdiv
          rw [hdiv, mul_one_div]
        have hlow_l2 : (((sub j (τ j)).card : ℝ≥0∞) ^ (pc / (2 * (d : ℝ)))) *
              ENNReal.ofReal lam ^ (pc / (d : ℝ)) ≤
            finsetL2Norm (S j) (aBig j) ^ (pc / (d : ℝ)) := by
          have h1 : ((sub j (τ j)).card : ℝ≥0∞) * ENNReal.ofReal lam ^ 2 ≤
              ∑ c ∈ S j, aBig j c ^ 2 := by
            calc ((sub j (τ j)).card : ℝ≥0∞) * ENNReal.ofReal lam ^ 2
                = ∑ _c ∈ sub j (τ j), ENNReal.ofReal lam ^ 2 := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ c ∈ sub j (τ j), aBig j c ^ 2 :=
                  Finset.sum_le_sum fun c hc ↦ by gcongr; exact (hband c hc).1
              _ ≤ ∑ c ∈ S j, aBig j c ^ 2 :=
                  Finset.sum_le_sum_of_subset (hsub_subset j (τ j))
          calc (((sub j (τ j)).card : ℝ≥0∞) ^ (pc / (2 * (d : ℝ)))) *
                  ENNReal.ofReal lam ^ (pc / (d : ℝ))
              = (((sub j (τ j)).card : ℝ≥0∞) * ENNReal.ofReal lam ^ 2) ^ (pc / (2 * (d : ℝ))) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
                  ← ENNReal.rpow_mul]
                congr 2; push_cast; ring
            _ ≤ (∑ c ∈ S j, aBig j c ^ 2) ^ (pc / (2 * (d : ℝ))) :=
                ENNReal.rpow_le_rpow h1 (by positivity)
            _ = finsetL2Norm (S j) (aBig j) ^ (pc / (d : ℝ)) := by
                rw [finsetL2Norm_def, ← ENNReal.rpow_mul]; congr 1; ring
        calc (((sub j (τ j)).card : ℝ≥0∞) ^ ((1 / 2 - 1 / q) * (pc / (d : ℝ)))) *
                (∑ p ∈ idx j, wPair j p) ^ (1 / ((d : ℝ) - 1))
            ≤ (((sub j (τ j)).card : ℝ≥0∞) ^ ((1 / 2 - 1 / q) * (pc / (d : ℝ)))) *
                (ENNReal.ofReal (Ctube * (2 : ℝ) ^ q * r ^ ((d : ℝ) - 1)) *
                  ((sub j (τ j)).card : ℝ≥0∞) * ENNReal.ofReal lam ^ q) ^ (1 / ((d : ℝ) - 1)) := by
              gcongr
          _ = ENNReal.ofReal ((Ctube * (2 : ℝ) ^ q) ^ (1 / ((d : ℝ) - 1)) * r) *
                ((((sub j (τ j)).card : ℝ≥0∞) ^ (pc / (2 * (d : ℝ)))) *
                  ENNReal.ofReal lam ^ (pc / (d : ℝ))) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ← ENNReal.rpow_mul, hlam_exp]
              have hcard_comb :
                  (((sub j (τ j)).card : ℝ≥0∞) ^ ((1 / 2 - 1 / q) * (pc / (d : ℝ)))) *
                    (((sub j (τ j)).card : ℝ≥0∞) ^ (1 / ((d : ℝ) - 1))) =
                  ((sub j (τ j)).card : ℝ≥0∞) ^ (pc / (2 * (d : ℝ))) := by
                have hnonneg1 : 0 ≤ (1 / 2 - 1 / q) * (pc / (d : ℝ)) := by
                  refine mul_nonneg ?_ (by positivity)
                  have : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hq_gt2.le
                  linarith
                rw [← ENNReal.rpow_add_of_nonneg _ _ hnonneg1 (by positivity), hcard_exp]
              have hc_simp :
                  ENNReal.ofReal (Ctube * (2 : ℝ) ^ q * r ^ ((d : ℝ) - 1)) ^ (1 / ((d : ℝ) - 1)) =
                    ENNReal.ofReal ((Ctube * (2 : ℝ) ^ q) ^ (1 / ((d : ℝ) - 1)) * r) := by
                rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr_pos.le,
                  mul_one_div_cancel (show (d : ℝ) - 1 ≠ 0 by linarith), Real.rpow_one]
              rw [hc_simp]
              calc (((sub j (τ j)).card : ℝ≥0∞) ^ ((1 / 2 - 1 / q) * (pc / (d : ℝ)))) *
                      (ENNReal.ofReal ((Ctube * (2 : ℝ) ^ q) ^ (1 / ((d : ℝ) - 1)) * r) *
                        ((sub j (τ j)).card : ℝ≥0∞) ^ (1 / ((d : ℝ) - 1)) *
                        ENNReal.ofReal lam ^ (pc / (d : ℝ)))
                  = ENNReal.ofReal ((Ctube * (2 : ℝ) ^ q) ^ (1 / ((d : ℝ) - 1)) * r) *
                      ((((sub j (τ j)).card : ℝ≥0∞) ^ ((1 / 2 - 1 / q) * (pc / (d : ℝ)))) *
                        ((sub j (τ j)).card : ℝ≥0∞) ^ (1 / ((d : ℝ) - 1)) *
                        ENNReal.ofReal lam ^ (pc / (d : ℝ))) := by ring
                _ = _ := by rw [hcard_comb]
          _ ≤ ENNReal.ofReal ((Ctube * (2 : ℝ) ^ q) ^ (1 / ((d : ℝ) - 1)) * r) *
                finsetL2Norm (S j) (aBig j) ^ (pc / (d : ℝ)) := by gcongr
      calc ∫⁻ x in Metric.closedBall x₀ (r * r),
              ∏ j : Fin d, finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ))
          ≤ ∫⁻ x in Metric.closedBall x₀ (r * r),
              (∏ j : Fin d,
                (((sub j (τ j)).card : ℝ≥0∞) ^ ((1 / 2 - 1 / q) * (pc / (d : ℝ))))) *
              ∏ j : Fin d,
                (∑ p ∈ idx j, wPair j p *
                  (euclidTube (aPair j p) (vPair j p) r).indicator 1 x) ^
                    (1 / ((d : ℝ) - 1)) :=
            setLIntegral_mono' measurableSet_closedBall hpt_kak
        _ = (∏ j : Fin d,
              (((sub j (τ j)).card : ℝ≥0∞) ^ ((1 / 2 - 1 / q) * (pc / (d : ℝ))))) *
            ∫⁻ x in Metric.closedBall x₀ (r * r),
              ∏ j : Fin d,
                (∑ p ∈ idx j, wPair j p *
                  (euclidTube (aPair j p) (vPair j p) r).indicator 1 x) ^
                    (1 / ((d : ℝ) - 1)) := by
            have hm_kak : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
                ∏ j : Fin d,
                  (∑ p ∈ idx j, wPair j p *
                    (euclidTube (aPair j p) (vPair j p) r).indicator 1 x) ^
                      (1 / ((d : ℝ) - 1)) := by
              refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
              refine (Finset.measurable_sum (idx j) fun p _ ↦ ?_).pow_const _
              refine measurable_const.mul (measurable_const.indicator ?_)
              have hcl : IsClosed (euclidTube (aPair j p) (vPair j p) r) :=
                isClosed_le (by fun_prop) continuous_const
              exact hcl.measurableSet
            exact lintegral_const_mul _ hm_kak
        _ ≤ (∏ j : Fin d,
              (((sub j (τ j)).card : ℝ≥0∞) ^ ((1 / 2 - 1 / q) * (pc / (d : ℝ))))) *
            (ENNReal.ofReal (r ^ d * Cmk * r ^ (ε / 2)) *
              ∏ j : Fin d, (∑ p ∈ idx j, wPair j p) ^ (1 / ((d : ℝ) - 1))) := by gcongr
        _ = ENNReal.ofReal (r ^ d * Cmk * r ^ (ε / 2)) *
              ∏ j : Fin d,
                ((((sub j (τ j)).card : ℝ≥0∞) ^ ((1 / 2 - 1 / q) * (pc / (d : ℝ)))) *
                  (∑ p ∈ idx j, wPair j p) ^ (1 / ((d : ℝ) - 1))) := by
            rw [mul_left_comm, ← Finset.prod_mul_distrib]
        _ ≤ ENNReal.ofReal (r ^ d * Cmk * r ^ (ε / 2)) *
              ∏ j : Fin d,
                (ENNReal.ofReal ((Ctube * (2 : ℝ) ^ q) ^ (1 / ((d : ℝ) - 1)) * r) *
                  finsetL2Norm (S j) (aBig j) ^ (pc / (d : ℝ))) := by
            exact mul_le_mul_right (Finset.prod_le_prod fun j _ ↦ hfac_dyad j) _
        _ ≤ ENNReal.ofReal (Cterm * r ^ (2 * (d : ℝ) + ε / 2)) *
              ∏ j : Fin d, finsetL2Norm (S j) (aBig j) ^ (pc / (d : ℝ)) := by
            rw [Finset.prod_mul_distrib, ← mul_assoc, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            have hpow : ((Ctube * (2 : ℝ) ^ q) ^ (1 / ((d : ℝ) - 1)) * r) ^ d =
                (Ctube * (2 : ℝ) ^ q) ^ ((d : ℝ) / ((d : ℝ) - 1)) * r ^ d := by
              rw [mul_pow, ← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
                one_div_mul_eq_div]
            rw [hpow]
            have hr_comb : r ^ d * r ^ (ε / 2) * r ^ d = r ^ (2 * (d : ℝ) + ε / 2) := by
              rw [← Real.rpow_natCast r d, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
              congr 1; ring
            calc r ^ d * Cmk * r ^ (ε / 2) *
                    ((Ctube * (2 : ℝ) ^ q) ^ ((d : ℝ) / ((d : ℝ) - 1)) * r ^ d)
                = Cdyad * (r ^ d * r ^ (ε / 2) * r ^ d) := by dsimp only [Cdyad]; ring
              _ = Cdyad * r ^ (2 * (d : ℝ) + ε / 2) := by rw [hr_comb]
              _ ≤ Cterm * r ^ (2 * (d : ℝ) + ε / 2) := by gcongr; exact le_max_right _ _
  -- Combine all `(N + 1) ^ d` tuples and apply `hN_poly` to absorb `(N + 1) ^ (pc / 2 + d)`.
  have hmeas_tau : ∀ τ : Fin d → Fin (N + 1),
      Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
        ∏ j : Fin d, finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ)) := by
    intro τ
    refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
    refine (?_ : Measurable fun x ↦ finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x)).pow_const _
    simp_rw [finsetL2Norm_def]
    refine (Finset.measurable_sum (sub j (τ j)) fun c _ ↦ ?_).pow_const (1 / 2 : ℝ)
    exact (measurable_weightedAvgLp hr_pos (F j c).continuous.measurable).pow_const 2
  calc ∫⁻ x in Metric.closedBall x₀ (r * r),
          ∏ j : Fin d, finsetL2Norm (S j) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ))
      ≤ ∫⁻ x in Metric.closedBall x₀ (r * r),
          (((N + 1 : ℕ) : ℝ≥0∞) ^ (pc / 2)) *
            ∑ τ : Fin d → Fin (N + 1),
              ∏ j : Fin d, finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ)) :=
        setLIntegral_mono' measurableSet_closedBall fun x _ ↦ hpt_expand x
    _ = (((N + 1 : ℕ) : ℝ≥0∞) ^ (pc / 2)) *
          ∑ τ : Fin d → Fin (N + 1),
            ∫⁻ x in Metric.closedBall x₀ (r * r),
              ∏ j : Fin d, finsetL2Norm (sub j (τ j)) (fun c ↦ aSmall j c x) ^ (pc / (d : ℝ)) := by
        rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun τ _ ↦ hmeas_tau τ),
          lintegral_finsetSum Finset.univ fun τ _ ↦ hmeas_tau τ]
    _ ≤ (((N + 1 : ℕ) : ℝ≥0∞) ^ (pc / 2)) *
          ∑ _τ : Fin d → Fin (N + 1),
            ENNReal.ofReal (Cterm * r ^ (2 * (d : ℝ) + ε / 2)) *
              ∏ j : Fin d, finsetL2Norm (S j) (aBig j) ^ (pc / (d : ℝ)) := by
        gcongr with τ _; exact hterm_bd τ
    _ ≤ ENNReal.ofReal (C * r ^ (2 * (d : ℝ) + ε)) *
          ∏ j : Fin d, finsetL2Norm (S j) (aBig j) ^ (pc / (d : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_natCast (N + 1), ← ENNReal.ofReal_natCast ((N + 1) ^ d),
          ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hN_pow : ((N + 1 : ℕ) : ℝ) ^ (pc / 2) * (((N + 1) ^ d : ℕ) : ℝ) ≤
            Cpow * r ^ (ε / 2) := by
          have h1 : ((N + 1 : ℕ) : ℝ) ^ (pc / 2) * (((N + 1) ^ d : ℕ) : ℝ) =
              ((N : ℝ) + 1) ^ (pc / 2 + (d : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← Real.rpow_natCast _ d,
              ← Real.rpow_add (by positivity)]
          rw [h1]
          have hR_pow : R ^ α = (Kcard + 1) ^ (((d : ℝ) / 2) * α) *
              r ^ (2 * (d : ℝ) ^ 2 * α) := by
            dsimp only [R]
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul hr_pos.le]
          calc ((N : ℝ) + 1) ^ (pc / 2 + (d : ℝ))
              ≤ (Clog * R ^ α) ^ (pc / 2 + (d : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hN_poly (by positivity)
            _ = (Clog * (Kcard + 1) ^ (((d : ℝ) / 2) * α) * r ^ (2 * (d : ℝ) ^ 2 * α)) ^
                  (pc / 2 + (d : ℝ)) := by rw [hR_pow, ← mul_assoc]
            _ = Cpow * r ^ (ε / 2) := by
                rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr_pos.le]
                congr 2
                dsimp only [α]
                field_simp [show (d : ℝ) ≠ 0 by linarith, show pc / 2 + (d : ℝ) ≠ 0 by positivity]
                ring
        calc ((N + 1 : ℕ) : ℝ) ^ (pc / 2) * (((N + 1) ^ d : ℕ) : ℝ) *
                (Cterm * r ^ (2 * (d : ℝ) + ε / 2))
            ≤ (Cpow * r ^ (ε / 2)) * (Cterm * r ^ (2 * (d : ℝ) + ε / 2)) := by gcongr
          _ = C * r ^ (2 * (d : ℝ) + ε) := by
              dsimp only [C]
              have hre : r ^ (ε / 2) * r ^ (2 * (d : ℝ) + ε / 2) = r ^ (2 * (d : ℝ) + ε) := by
                rw [← Real.rpow_add hr_pos]; congr 1; ring
              calc Cpow * r ^ (ε / 2) * (Cterm * r ^ (2 * (d : ℝ) + ε / 2))
                  = (Cpow * Cterm) * (r ^ (ε / 2) * r ^ (2 * (d : ℝ) + ε / 2)) := by ring
                _ = Cpow * Cterm * r ^ (2 * (d : ℝ) + ε) := by rw [hre]

/-- **Continuous Global Ball Inflation**: integrating `localBallInflation` over
$x_0 \in \mathbb{R}^d$ via Tonelli inflates `multilinearAvgNorm` from radius $r$ to radius $r^2$
at the cost of $C r^\varepsilon$ and weight-exponent shift $2 d + 2$. -/
theorem globalBallInflation {d : ℕ} (hd : 2 ≤ d) {ν ε E' Kcard : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) (hE' : (d : ℝ) < E') (hKcard : 0 < Kcard) :
    ∃ C > (0 : ℝ), ∀ {r : ℝ}, 1 ≤ r →
      ∀ (S : Fin d → Finset (EuclideanSpace ℝ (Fin (d - 1)))),
        (∀ j, ∀ c ∈ S j, ‖c‖ ≤ 1) →
        (∀ j, ((S j).card : ℝ) ≤ Kcard * r ^ ((d : ℝ) - 1)) →
        (∀ f : Fin d → EuclideanSpace ℝ (Fin (d - 1)), (∀ j, f j ∈ S j) →
          ν ≤ |(dirMatrix (fun j ↦ paraboloidNormal (f j))).det|) →
        ∀ (F : Fin d → EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          (∀ j, ∀ c ∈ S j,
            tsupport ((𝓕 (F j c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
                EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c (r ^ (-(2 : ℝ)))) →
          multilinearAvgNorm (paraboloidInflationExp d) r (E' + 2 * (d : ℝ) + 2) S
              (fun j c ↦ (F j c : EuclideanSpace ℝ (Fin d) → ℂ)) ≤
            ENNReal.ofReal (C * r ^ ε) *
              multilinearAvgNorm (paraboloidInflationExp d) (r * r) E' S
                (fun j c ↦ (F j c : EuclideanSpace ℝ (Fin d) → ℂ)) := by
  set pc : ℝ := paraboloidCriticalReal d
  set q : ℝ := paraboloidInflationExp d
  have hpc_gt2 : 2 < pc := paraboloidCriticalReal_gt_two hd
  have hpc0 : 0 < pc := by linarith
  let ε' : ℝ := ε * pc
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨Cloc, hCloc_pos, hloc⟩ := localBallInflation hd hν hε'_pos hE' hKcard
  let B1 : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hB1_pos : 0 < B1 :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hB1_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = ENNReal.ofReal B1 :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  let C : ℝ := (Cloc / B1) ^ (1 / pc)
  refine ⟨C, by positivity, fun {r} hr S hSc hScard hdet F hF ↦ ?_⟩
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hr2_pos : 0 < r * r := by positivity
  let G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
    ∏ j : Fin d,
      finsetL2Norm (S j) (fun c ↦ weightedAvgLp q r (E' + 2 * (d : ℝ) + 2) (F j c) x) ^
        (pc / (d : ℝ))
  let H : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x₀ ↦
    ∏ j : Fin d,
      finsetL2Norm (S j) (fun c ↦ weightedAvgLp q (r * r) E' (F j c) x₀) ^ (pc / (d : ℝ))
  have hG_meas : Measurable G := by
    refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
    refine (?_ : Measurable fun x ↦ finsetL2Norm (S j) _).pow_const _
    simp_rw [finsetL2Norm_def]
    refine (Finset.measurable_sum (S j) fun c _ ↦ ?_).pow_const (1 / 2 : ℝ)
    exact (measurable_weightedAvgLp hr_pos (F j c).continuous.measurable).pow_const 2
  have hball_set : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      p.2 ∈ Metric.closedBall p.1 (r * r)} := by
    have hcl : IsClosed {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        dist p.2 p.1 ≤ r * r} :=
      isClosed_le (continuous_snd.dist continuous_fst) continuous_const
    exact hcl.measurableSet
  have hjoint : AEMeasurable
      (Function.uncurry fun x₀ x : EuclideanSpace ℝ (Fin d) ↦
        (Metric.closedBall x₀ (r * r)).indicator G x) (volume.prod volume) := by
    have hrew : (Function.uncurry fun x₀ x : EuclideanSpace ℝ (Fin d) ↦
        (Metric.closedBall x₀ (r * r)).indicator G x) =
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          p.2 ∈ Metric.closedBall p.1 (r * r)}.indicator (fun p ↦ G p.2) := by
      ext ⟨x₀, x⟩
      by_cases h : x ∈ Metric.closedBall x₀ (r * r)
      · rw [Function.uncurry_apply_pair, Set.indicator_of_mem h,
          Set.indicator_of_mem (show (x₀, x) ∈ _ from h)]
      · rw [Function.uncurry_apply_pair, Set.indicator_of_notMem h,
          Set.indicator_of_notMem (show (x₀, x) ∉ _ from h)]
    rw [hrew]
    exact ((hG_meas.comp measurable_snd).indicator hball_set).aemeasurable
  have hvol_r2 : ∀ x : EuclideanSpace ℝ (Fin d),
      volume (Metric.closedBall x (r * r)) = ENNReal.ofReal (B1 * r ^ (2 * (d : ℝ))) := fun x ↦ by
    rw [Measure.addHaar_closedBall volume x hr2_pos.le, finrank_euclideanSpace_fin,
      hB1_eq, ← ENNReal.ofReal_mul (by positivity), mul_comm B1]
    congr 1
    rw [← Real.rpow_natCast (r * r) d, ← sq, ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr_pos.le]
    push_cast; rfl
  have htonelli : ENNReal.ofReal (B1 * r ^ (2 * (d : ℝ))) * ∫⁻ x, G x =
      ∫⁻ x₀, ∫⁻ x in Metric.closedBall x₀ (r * r), G x := by
    have hlhs : ∫⁻ x₀, ∫⁻ x in Metric.closedBall x₀ (r * r), G x =
        ∫⁻ x, ∫⁻ x₀, (Metric.closedBall x₀ (r * r)).indicator G x := by
      simp_rw [← lintegral_indicator measurableSet_closedBall]
      exact lintegral_lintegral_swap hjoint
    rw [hlhs]
    have hinner : ∀ x, ∫⁻ x₀, (Metric.closedBall x₀ (r * r)).indicator G x =
        ENNReal.ofReal (B1 * r ^ (2 * (d : ℝ))) * G x := fun x ↦ by
      have hrew : (fun x₀ ↦ (Metric.closedBall x₀ (r * r)).indicator G x) =
          (Metric.closedBall x (r * r)).indicator (fun _ ↦ G x) := by
        ext x₀
        have hsym : x ∈ Metric.closedBall x₀ (r * r) ↔ x₀ ∈ Metric.closedBall x (r * r) := by
          simp only [Metric.mem_closedBall, dist_comm]
        by_cases h : x₀ ∈ Metric.closedBall x (r * r)
        · rw [Set.indicator_of_mem (hsym.mpr h), Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem (mt hsym.mp h), Set.indicator_of_notMem h]
      rw [hrew, lintegral_indicator measurableSet_closedBall, setLIntegral_const,
        hvol_r2 x, mul_comm]
    simp_rw [hinner]
    exact (lintegral_const_mul _ hG_meas).symm
  have hint_le : ENNReal.ofReal (B1 * r ^ (2 * (d : ℝ))) * ∫⁻ x, G x ≤
      ENNReal.ofReal (Cloc * r ^ (2 * (d : ℝ) + ε')) * ∫⁻ x₀, H x₀ := by
    rw [htonelli]
    calc ∫⁻ x₀, ∫⁻ x in Metric.closedBall x₀ (r * r), G x
        ≤ ∫⁻ x₀, ENNReal.ofReal (Cloc * r ^ (2 * (d : ℝ) + ε')) * H x₀ :=
          lintegral_mono fun x₀ ↦ hloc hr x₀ S hSc hScard hdet F hF
      _ = ENNReal.ofReal (Cloc * r ^ (2 * (d : ℝ) + ε')) * ∫⁻ x₀, H x₀ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hfac_eq : ENNReal.ofReal (Cloc * r ^ (2 * (d : ℝ) + ε')) =
      ENNReal.ofReal (B1 * r ^ (2 * (d : ℝ))) * ENNReal.ofReal ((Cloc / B1) * r ^ ε') := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_add hr_pos]
    field_simp [hB1_pos.ne']
  rw [hfac_eq, mul_assoc] at hint_le
  have hdiv_le : ∫⁻ x, G x ≤ ENNReal.ofReal ((Cloc / B1) * r ^ ε') * ∫⁻ x₀, H x₀ :=
    (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).mp hint_le
  unfold multilinearAvgNorm
  calc (∫⁻ x, G x) ^ (1 / pc)
      ≤ (ENNReal.ofReal ((Cloc / B1) * r ^ ε') * ∫⁻ x₀, H x₀) ^ (1 / pc) :=
        ENNReal.rpow_le_rpow hdiv_le (by positivity)
    _ = ENNReal.ofReal ((Cloc / B1) * r ^ ε') ^ (1 / pc) * (∫⁻ x₀, H x₀) ^ (1 / pc) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (C * r ^ ε) * (∫⁻ x₀, H x₀) ^ (1 / pc) := by
        congr 1
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr_pos.le]
        dsimp only [C, ε']
        congr 2
        field_simp [hpc0.ne']

end GlobalBallInflation

end MeasureTheory
