module

public import PaperLib.Probability.RandomWalk.SpitzerSurvival.QuantitativeBound

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.IdentDistribIndep

/-!
# Symmetric Origin-Return Summability and Discrete Convolution Exponentials

Establishes the symmetric Berry–Esseen origin-return bound and summability of
`P(walkSum X (j + 1) = 0) / (j + 1)` together with the discrete convolution power-series algebra
for `exp (-∑ d_j z^j)` under `d_j = O(j⁻¹/² / j)` decay, used in
`PaperLib.Probability.RandomWalk.SpitzerSurvival.Asymptotics` to prove the sharp symmetric
strict survival asymptotic.

## Main declarations

- `ProbabilityTheory.prob_walkSum_lt_zero_of_symm`: symmetry identity
  `P(S_k < 0) = (1 - P(S_k = 0)) / 2`.
- `ProbabilityTheory.prob_walkSum_eq_zero_le`: quantitative Berry–Esseen upper bound
  `P(S_k = 0) ≤ 54 * E|X_0|^3 / (σ^3 * √k)`.
- `ProbabilityTheory.summable_prob_walkSum_eq_zero_div`: summability of `P(S_{j+1} = 0) / (j + 1)`
  for symmetric i.i.d. real increments with positive variance and finite third moment.
- `ProbabilityTheory.spitzerDecaySeq`, `ProbabilityTheory.seqConvPow`,
  `ProbabilityTheory.exp_neg_tsum_eq_tsum_coeffs`: discrete convolution power-series expansion of
  `exp (-∑ d_j z^j)` on `|z| ≤ 1` with `O(n⁻³/²)` coefficient decay.
-/

@[expose] public section

open Filter Finset MeasureTheory PaperLib.Probability Real
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### 1. Symmetry, Berry–Esseen origin bound, and summability -/

section SymmetricOrigin

private lemma identDistrib_neg_walkSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hsymm : IdentDistrib (fun ω ↦ -X 0 ω) (X 0) P P) (k : ℕ) :
    IdentDistrib (fun ω ↦ -walkSum X k ω) (walkSum X k) P P := by
  have hneg_id : ∀ j : ℕ, IdentDistrib (fun ω ↦ -X j ω) (X j) P P := fun j ↦
    ((hident j).comp measurable_neg).trans (hsymm.trans (hident j).symm)
  have hneg_ind : iIndepFun (fun j ω ↦ -X j ω) P :=
    hind.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hpi : IdentDistrib (fun ω (i : Fin k) ↦ -X i.1 ω) (fun ω (i : Fin k) ↦ X i.1 ω) P P :=
    IdentDistrib.pi (fun i ↦ hneg_id i.1)
      (hneg_ind.precomp (g := fun i : Fin k ↦ i.1) fun _ _ h ↦ Fin.ext h)
      (hind.precomp (g := fun i : Fin k ↦ i.1) fun _ _ h ↦ Fin.ext h)
  have hsum := hpi.comp (u := fun x : Fin k → ℝ ↦ ∑ i, x i)
    (Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _)
  convert hsum using 1
  · ext ω; simp only [Function.comp_apply, walkSum_def, ← Finset.sum_neg_distrib]
    exact (Fin.sum_univ_eq_sum_range (fun i ↦ -X i ω) k).symm
  · ext ω; simp only [Function.comp_apply, walkSum_def]
    exact (Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) k).symm

/-- A symmetric real-valued random variable has zero Bochner integral. -/
theorem integral_eq_zero_of_symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hsymm : IdentDistrib (fun ω ↦ -Y ω) Y P P) : ∫ ω, Y ω ∂P = 0 := by
  have h := hsymm.integral_eq
  rw [integral_neg] at h; linarith

/-- For a symmetric i.i.d. random walk, `P(S_k < 0) = (1 - P(S_k = 0)) / 2`. -/
theorem prob_walkSum_lt_zero_of_symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hsymm : IdentDistrib (fun ω ↦ -X 0 ω) (X 0) P P) (k : ℕ) :
    P.real {ω | walkSum X k ω < 0} = (1 - P.real {ω | walkSum X k ω = 0}) / 2 := by
  have hae : AEMeasurable (walkSum X k) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst
  have hsymmS := identDistrib_neg_walkSum hind hident hsymm k
  have hlt_eq_gt : P.real {ω | walkSum X k ω < 0} = P.real {ω | 0 < walkSum X k ω} := by
    have h := congrArg ENNReal.toReal
      (hsymmS.measure_mem_eq (s := Set.Iio (0 : ℝ)) measurableSet_Iio)
    have h1 : (fun ω ↦ -walkSum X k ω) ⁻¹' Set.Iio (0 : ℝ) = {ω | 0 < walkSum X k ω} := by
      ext ω; simp
    have h2 : walkSum X k ⁻¹' Set.Iio (0 : ℝ) = {ω | walkSum X k ω < 0} := rfl
    rw [h1, h2] at h
    simpa only [measureReal_def] using h.symm
  have heq_m : NullMeasurableSet {ω | walkSum X k ω = 0} P :=
    hae.nullMeasurableSet_preimage (measurableSet_singleton 0)
  have hgt_m : NullMeasurableSet {ω | 0 < walkSum X k ω} P :=
    hae.nullMeasurableSet_preimage measurableSet_Ioi
  have huniv : ({ω | walkSum X k ω < 0} ∪ {ω | walkSum X k ω = 0}) ∪
      {ω | 0 < walkSum X k ω} = Set.univ := by
    ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_trichotomy (walkSum X k ω) 0 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hd1 : Disjoint {ω | walkSum X k ω < 0} {ω | walkSum X k ω = 0} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ ne_of_lt h1 h2
  have hd2 : Disjoint ({ω | walkSum X k ω < 0} ∪ {ω | walkSum X k ω = 0})
      {ω | 0 < walkSum X k ω} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [Set.mem_union, Set.mem_ofPred_eq] at h1 h2
      rcases h1 with h1 | h1 <;> linarith
  have hadd1 := measure_union₀ heq_m hd1.aedisjoint
  have hadd2 := measure_union₀ hgt_m hd2.aedisjoint
  rw [huniv, measure_univ, hadd1] at hadd2
  have hreal := congrArg ENNReal.toReal hadd2
  rw [ENNReal.toReal_one, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
    measure_ne_top _ _⟩) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  change 1 = P.real {ω | walkSum X k ω < 0} + P.real {ω | walkSum X k ω = 0} +
      P.real {ω | 0 < walkSum X k ω} at hreal
  linarith

/-- Quantitative Berry–Esseen upper bound on the origin-return probability `P(walkSum X k = 0)`. -/
theorem prob_walkSum_eq_zero_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hsq : 0 < ∫ ω, X 0 ω ^ 2 ∂P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | walkSum X k ω = 0} ≤
      54 * (∫ ω, |X 0 ω| ^ 3 ∂P) / ((√(∫ ω, X 0 ω ^ 2 ∂P)) ^ 3 * √(k : ℝ)) := by
  have hvar_eq : Var[X 0; P] = ∫ ω, X 0 ω ^ 2 ∂P := by
    rw [variance_eq_integral (hident 0).aemeasurable_fst, hmean]; simp only [sub_zero]
  have hvar_pos : 0 < Var[X 0; P] := hvar_eq.symm ▸ hsq
  let σ : ℝ := √(∫ ω, X 0 ω ^ 2 ∂P)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hsq
  let E : ℝ := 27 * (∫ ω, |X 0 ω| ^ 3 ∂P) / (σ ^ 3 * √(k : ℝ))
  have hae : AEMeasurable (walkSum X k) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε * (σ * √(k : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hsub : {ω | walkSum X k ω = 0} ⊆ {ω | walkSum X k ω ≤ 0} \ {ω | walkSum X k ω ≤ -δ} := by
    intro ω hω
    refine ⟨le_of_eq hω, ?_⟩
    change ¬ walkSum X k ω ≤ -δ
    rw [hω]; linarith
  have hle_diff : P.real {ω | walkSum X k ω = 0} ≤
      P.real {ω | walkSum X k ω ≤ 0} - P.real {ω | walkSum X k ω ≤ -δ} := by
    have hsub_ev : {ω | walkSum X k ω ≤ -δ} ⊆ {ω | walkSum X k ω ≤ 0} :=
      fun ω (h : walkSum X k ω ≤ -δ) ↦ le_trans h (by linarith)
    have hmeas_neg : NullMeasurableSet {ω | walkSum X k ω ≤ -δ} P :=
      hae.nullMeasurableSet_preimage measurableSet_Iic
    have hunion : {ω | walkSum X k ω ≤ 0} =
        ({ω | walkSum X k ω ≤ 0} \ {ω | walkSum X k ω ≤ -δ}) ∪ {ω | walkSum X k ω ≤ -δ} :=
      (Set.sdiff_union_of_subset hsub_ev).symm
    have hdisj : Disjoint ({ω | walkSum X k ω ≤ 0} \ {ω | walkSum X k ω ≤ -δ})
        {ω | walkSum X k ω ≤ -δ} := disjoint_sdiff_self_left
    have hadd := measure_union₀ hmeas_neg hdisj.aedisjoint
    rw [← hunion] at hadd
    have hreal : P.real {ω | walkSum X k ω ≤ 0} =
        P.real ({ω | walkSum X k ω ≤ 0} \ {ω | walkSum X k ω ≤ -δ}) +
          P.real {ω | walkSum X k ω ≤ -δ} := by
      simp only [measureReal_def, hadd]
      exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    have hmono := measureReal_mono (μ := P) hsub
    linarith
  have hbe0 := abs_measureReal_walkSum_le_sub_cdf_le hind hident hint3 hvar_pos hk 0
  have hbeδ := abs_measureReal_walkSum_le_sub_cdf_le hind hident hint3 hvar_pos hk (-δ)
  rw [hmean, hvar_eq] at hbe0 hbeδ
  simp only [mul_zero, sub_zero, zero_div, cdf_gaussianReal_zero_one_zero] at hbe0
  simp only [mul_zero, sub_zero] at hbeδ
  have hargδ : -δ / (σ * √(k : ℝ)) = -ε := by
    dsimp only [δ]; field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne']
  rw [show √(∫ ω, X 0 ω ^ 2 ∂P) = σ from rfl, hargδ] at hbeδ
  have hlip : |cdf (gaussianReal 0 1) (-ε) - 1 / 2| ≤ ε := by
    simpa [abs_neg, abs_of_pos hε] using abs_cdf_gaussianReal_zero_one_sub_half_le (-ε)
  have h1 := (le_abs_self _).trans hbe0
  have h2 := (neg_le_abs _).trans hbeδ
  have h3 := (neg_le_abs _).trans hlip
  have h2E : 54 * (∫ ω, |X 0 ω| ^ 3 ∂P) / (σ ^ 3 * √(k : ℝ)) = 2 * E := by
    dsimp only [E]; ring
  rw [h2E]; linarith

/-- For i.i.d. symmetric real random variables `X : ℕ → Ω → ℝ` with positive second moment and
integrable third absolute moment, the series `∑' j, P(walkSum X (j + 1) = 0) / (j + 1)` converges.
-/
theorem summable_prob_walkSum_eq_zero_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hsymm : IdentDistrib (fun ω ↦ -X 0 ω) (X 0) P P)
    (hsq : 0 < ∫ ω, X 0 ω ^ 2 ∂P) (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) :
    Summable (fun j : ℕ ↦ P.real {ω | walkSum X (j + 1) ω = 0} / ((j : ℝ) + 1)) := by
  have hmean : ∫ ω, X 0 ω ∂P = 0 := integral_eq_zero_of_symm hsymm
  let C0 : ℝ := 54 * (∫ ω, |X 0 ω| ^ 3 ∂P) / (√(∫ ω, X 0 ω ^ 2 ∂P)) ^ 3
  refine Summable.of_nonneg_of_le (fun j ↦ div_nonneg measureReal_nonneg (by positivity))
    (fun j ↦ ?_) (summable_inv_nat_mul_sqrt.mul_left C0)
  have hbd := prob_walkSum_eq_zero_le hind hident hmean hsq hint3 (Nat.succ_pos j)
  have hj_pos : (0 : ℝ) < (j + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  have hcast : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast]
  calc P.real {ω | walkSum X (j + 1) ω = 0} / ((j + 1 : ℕ) : ℝ)
      ≤ (54 * (∫ ω, |X 0 ω| ^ 3 ∂P) /
          ((√(∫ ω, X 0 ω ^ 2 ∂P)) ^ 3 * √((j + 1 : ℕ) : ℝ))) / ((j + 1 : ℕ) : ℝ) := by
        gcongr
    _ = C0 * (((j + 1 : ℕ) : ℝ) * √((j + 1 : ℕ) : ℝ))⁻¹ := by
        dsimp only [C0]
        field_simp [(Real.sqrt_pos.mpr hsq).ne', hj_pos.ne', (Real.sqrt_pos.mpr hj_pos).ne']

end SymmetricOrigin

/-! ### 2. Discrete convolution algebra for `exp (-∑ d_j z^j)` -/

section DiscreteConvolution

/-- Discrete Cauchy convolution of two real sequences. -/
def seqConv (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), a j * b (n - j)

/-- Definitional unfolding of `seqConv`. -/
theorem seqConv_def (a b : ℕ → ℝ) (n : ℕ) :
    seqConv a b n = ∑ j ∈ Finset.range (n + 1), a j * b (n - j) := rfl

/-- Iterated `r`-fold discrete Cauchy convolution power of a real sequence `d`. -/
def seqConvPow (d : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | r + 1, n => seqConv (seqConvPow d r) d n

/-- Base case `seqConvPow d 0 n`. -/
@[simp]
theorem seqConvPow_zero (d : ℕ → ℝ) (n : ℕ) :
    seqConvPow d 0 n = if n = 0 then 1 else 0 := rfl

/-- Successor step `seqConvPow d (r + 1) n`. -/
@[simp]
theorem seqConvPow_succ (d : ℕ → ℝ) (r n : ℕ) :
    seqConvPow d (r + 1) n = seqConv (seqConvPow d r) d n := rfl

/-- Reference `n⁻³/²` decay sequence (`0` at `0`, `(n * √n)⁻¹` for `n ≥ 1`). -/
noncomputable def spitzerDecaySeq (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((n : ℝ) * √(n : ℝ))⁻¹

/-- Definitional unfolding of `spitzerDecaySeq`. -/
theorem spitzerDecaySeq_def (n : ℕ) :
    spitzerDecaySeq n = if n = 0 then 0 else ((n : ℝ) * √(n : ℝ))⁻¹ := rfl

@[simp]
theorem spitzerDecaySeq_zero : spitzerDecaySeq 0 = 0 := by simp [spitzerDecaySeq]

@[simp]
theorem spitzerDecaySeq_succ (n : ℕ) :
    spitzerDecaySeq (n + 1) = (((n + 1 : ℕ) : ℝ) * √((n + 1 : ℕ) : ℝ))⁻¹ := by
  simp [spitzerDecaySeq]

theorem spitzerDecaySeq_nonneg (n : ℕ) : 0 ≤ spitzerDecaySeq n := by
  dsimp [spitzerDecaySeq]; split_ifs <;> positivity

theorem summable_spitzerDecaySeq : Summable spitzerDecaySeq := by
  rw [← summable_nat_add_iff 1]
  refine summable_inv_nat_mul_sqrt.congr fun k ↦ ?_
  simp [spitzerDecaySeq]

private lemma seqConvPow_zero_of_lt {d : ℕ → ℝ} (hd0 : d 0 = 0) :
    ∀ {r n : ℕ}, n < r → seqConvPow d r n = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | r + 1, n, h => by
      simp only [seqConvPow, seqConv]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjr : j < r
      · rw [seqConvPow_zero_of_lt hd0 hjr, zero_mul]
      · have hnj : n - j = 0 := by omega
        rw [hnj, hd0, mul_zero]

private lemma seqConvPow_nonneg {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n) :
    ∀ r n, 0 ≤ seqConvPow d r n
  | 0, n => by dsimp [seqConvPow]; split_ifs <;> norm_num
  | r + 1, n => by
      dsimp only [seqConvPow, seqConv]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (seqConvPow_nonneg hd r j) (hd (n - j))

private lemma seqConv_spitzerDecaySeq_le (n : ℕ) :
    seqConv spitzerDecaySeq spitzerDecaySeq n ≤
      (4 * √2 * ∑' j, spitzerDecaySeq j) * spitzerDecaySeq n := by
  rcases n with _ | n
  · simp [seqConv, spitzerDecaySeq]
  · set m := n + 1 with hm_def
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hhalf_bd : ∀ k : ℕ, m ≤ 2 * k → spitzerDecaySeq k ≤ 2 * √2 * spitzerDecaySeq m :=
      fun k hk ↦ by
      have hk_ne : k ≠ 0 := by omega
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
      simp only [spitzerDecaySeq, hk_ne, Nat.succ_ne_zero, ↓reduceIte, hm_def]
      have hkm : (m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hk
      have hsq : √(m : ℝ) ≤ √2 * √(k : ℝ) := by
        rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt hkm
      have hprod : (m : ℝ) * √(m : ℝ) ≤ 2 * √2 * ((k : ℝ) * √(k : ℝ)) := by
        calc (m : ℝ) * √(m : ℝ) ≤ (2 * (k : ℝ)) * (√2 * √(k : ℝ)) :=
              mul_le_mul hkm hsq (Real.sqrt_nonneg _) (by positivity)
          _ = 2 * √2 * ((k : ℝ) * √(k : ℝ)) := by ring
      rw [← hm_def, inv_le_iff_one_le_mul₀' (by positivity)]
      calc (1 : ℝ) = ((m : ℝ) * √(m : ℝ)) * ((m : ℝ) * √(m : ℝ))⁻¹ :=
            (mul_inv_cancel₀ (by positivity)).symm
        _ ≤ (2 * √2 * ((k : ℝ) * √(k : ℝ))) * ((m : ℝ) * √(m : ℝ))⁻¹ := by gcongr
        _ = (k : ℝ) * √(k : ℝ) * (2 * √2 * ((m : ℝ) * √(m : ℝ))⁻¹) := by ring
    have hterm : ∀ j ∈ Finset.range (m + 1),
        spitzerDecaySeq j * spitzerDecaySeq (m - j) ≤
          2 * √2 * spitzerDecaySeq m * (spitzerDecaySeq j + spitzerDecaySeq (m - j)) :=
      fun j hj ↦ by
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdm : 0 ≤ 2 * √2 * spitzerDecaySeq m :=
        mul_nonneg (by positivity) (spitzerDecaySeq_nonneg m)
      rcases le_or_gt m (2 * j) with hge | hlt
      · calc spitzerDecaySeq j * spitzerDecaySeq (m - j)
            ≤ (2 * √2 * spitzerDecaySeq m) * spitzerDecaySeq (m - j) :=
              mul_le_mul_of_nonneg_right (hhalf_bd j hge) (spitzerDecaySeq_nonneg _)
          _ ≤ (2 * √2 * spitzerDecaySeq m) * (spitzerDecaySeq j + spitzerDecaySeq (m - j)) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (spitzerDecaySeq_nonneg j)) hdm
      · have hge2 : m ≤ 2 * (m - j) := by omega
        calc spitzerDecaySeq j * spitzerDecaySeq (m - j)
            ≤ spitzerDecaySeq j * (2 * √2 * spitzerDecaySeq m) :=
              mul_le_mul_of_nonneg_left (hhalf_bd (m - j) hge2) (spitzerDecaySeq_nonneg _)
          _ = (2 * √2 * spitzerDecaySeq m) * spitzerDecaySeq j := mul_comm _ _
          _ ≤ (2 * √2 * spitzerDecaySeq m) * (spitzerDecaySeq j + spitzerDecaySeq (m - j)) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (spitzerDecaySeq_nonneg (m - j)))
                hdm
    have hsum_le : ∑ j ∈ Finset.range (m + 1), spitzerDecaySeq j ≤ ∑' j, spitzerDecaySeq j :=
      summable_spitzerDecaySeq.sum_le_tsum _ fun _ _ ↦ spitzerDecaySeq_nonneg _
    have hsum_rev : ∑ j ∈ Finset.range (m + 1), spitzerDecaySeq (m - j) =
        ∑ j ∈ Finset.range (m + 1), spitzerDecaySeq j := by
      refine Finset.sum_nbij (fun j ↦ m - j)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j₁ h₁ j₂ h₂ h ↦ by
          have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; dsimp at h; omega)
        (fun k hk ↦ ⟨m - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
          by have := Finset.mem_range.mp hk; dsimp; omega⟩)
        (fun _ _ ↦ rfl)
    calc seqConv spitzerDecaySeq spitzerDecaySeq m
        ≤ ∑ j ∈ Finset.range (m + 1),
            2 * √2 * spitzerDecaySeq m * (spitzerDecaySeq j + spitzerDecaySeq (m - j)) :=
          Finset.sum_le_sum hterm
      _ = 2 * √2 * spitzerDecaySeq m *
            ((∑ j ∈ Finset.range (m + 1), spitzerDecaySeq j) +
              ∑ j ∈ Finset.range (m + 1), spitzerDecaySeq (m - j)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 4 * √2 * spitzerDecaySeq m * ∑ j ∈ Finset.range (m + 1), spitzerDecaySeq j := by
          rw [hsum_rev]; ring
      _ ≤ (4 * √2 * ∑' j, spitzerDecaySeq j) * spitzerDecaySeq m := by
          have hdm := spitzerDecaySeq_nonneg m
          have hmul := mul_le_mul_of_nonneg_left hsum_le
            (by positivity : 0 ≤ 4 * √2 * spitzerDecaySeq m)
          linarith

private lemma seqConvPow_le_of_le_spitzerDecaySeq {d : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hd0 : ∀ n, 0 ≤ d n) (hd_le : ∀ n, d n ≤ B * spitzerDecaySeq n) :
    ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ,
      seqConvPow d r n ≤
        B ^ r * (4 * √2 * ∑' j, spitzerDecaySeq j) ^ (r - 1) * spitzerDecaySeq n
  | 0, hr, _ => absurd hr (by omega)
  | 1, _, n => by
      simp only [seqConvPow, seqConv, pow_one, Nat.sub_self, pow_zero, mul_one]
      rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) (by simp)]
      simpa using hd_le n
  | r + 2, _, n => by
      let K : ℝ := 4 * √2 * ∑' j, spitzerDecaySeq j
      have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (tsum_nonneg spitzerDecaySeq_nonneg)
      have ih := seqConvPow_le_of_le_spitzerDecaySeq hB hd0 hd_le (r + 1) (Nat.succ_pos r)
      simp only [seqConvPow, Nat.add_sub_cancel] at ih ⊢
      calc seqConv (seqConvPow d (r + 1)) d n
          ≤ seqConv (fun j ↦ B ^ (r + 1) * K ^ r * spitzerDecaySeq j)
              (fun j ↦ B * spitzerDecaySeq j) n := by
            refine Finset.sum_le_sum fun j _ ↦
              mul_le_mul (ih j) (hd_le (n - j)) (hd0 (n - j))
                (mul_nonneg (mul_nonneg (pow_nonneg hB _) (pow_nonneg hK_nn _))
                  (spitzerDecaySeq_nonneg j))
        _ = B ^ (r + 2) * K ^ r * seqConv spitzerDecaySeq spitzerDecaySeq n := by
            simp only [seqConv, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ B ^ (r + 2) * K ^ r * (K * spitzerDecaySeq n) :=
            mul_le_mul_of_nonneg_left (seqConv_spitzerDecaySeq_le n)
              (mul_nonneg (pow_nonneg hB _) (pow_nonneg hK_nn _))
        _ = B ^ (r + 2) * K ^ (r + 1) * spitzerDecaySeq n := by ring

private lemma tsum_seqConvPow_mul_pow {d : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hd0 : ∀ n, 0 ≤ d n) (hd_le : ∀ n, d n ≤ B * spitzerDecaySeq n)
    {z : ℝ} (hz : |z| ≤ 1) :
    ∀ r : ℕ, ∑' n : ℕ, seqConvPow d r n * z ^ n = (∑' j : ℕ, d j * z ^ j) ^ r
  | 0 => by
      simp only [seqConvPow, pow_zero]
      rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
      simp
  | r + 1 => by
      have hd_sum : Summable (fun j : ℕ ↦ ‖d j * z ^ j‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
          (summable_spitzerDecaySeq.mul_left B)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd0 j), abs_pow]
        calc d j * |z| ^ j ≤ (B * spitzerDecaySeq j) * 1 :=
              mul_le_mul (hd_le j) (pow_le_one₀ (abs_nonneg z) hz) (pow_nonneg (abs_nonneg z) j)
                (mul_nonneg hB (spitzerDecaySeq_nonneg j))
          _ = B * spitzerDecaySeq j := mul_one _
      have hr_sum : Summable (fun n : ℕ ↦ ‖seqConvPow d r n * z ^ n‖) := by
        rcases r with _ | r
        · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
          have hn0 : n ≠ 0 := by simpa using hn
          simp [seqConvPow, hn0]
        · let K : ℝ := 4 * √2 * ∑' j, spitzerDecaySeq j
          have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (tsum_nonneg spitzerDecaySeq_nonneg)
          refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
            (summable_spitzerDecaySeq.mul_left (B ^ (r + 1) * K ^ r))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (seqConvPow_nonneg hd0 _ _), abs_pow]
          have hbd := seqConvPow_le_of_le_spitzerDecaySeq hB hd0 hd_le (r + 1) (Nat.succ_pos r) n
          calc seqConvPow d (r + 1) n * |z| ^ n
              ≤ (B ^ (r + 1) * K ^ r * spitzerDecaySeq n) * 1 :=
                mul_le_mul (by simpa only [Nat.add_sub_cancel] using hbd)
                  (pow_le_one₀ (abs_nonneg z) hz) (pow_nonneg (abs_nonneg z) n)
                  (mul_nonneg (mul_nonneg (pow_nonneg hB _) (pow_nonneg hK_nn _))
                    (spitzerDecaySeq_nonneg n))
            _ = B ^ (r + 1) * K ^ r * spitzerDecaySeq n := mul_one _
      rw [pow_succ, ← tsum_seqConvPow_mul_pow hB hd0 hd_le hz r,
        tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hr_sum hd_sum]
      refine tsum_congr fun n ↦ ?_
      simp only [seqConvPow, seqConv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hpow : z ^ j * z ^ (n - j) = z ^ n := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [← hpow]; ring

/-- Power-series expansion of `exp (-∑' j, d j * z ^ j)` on `|z| ≤ 1` under `d n ≤ B * n⁻³/²`,
with `O(n⁻³/²)` coefficient decay and absolute summability. -/
theorem exp_neg_tsum_eq_tsum_coeffs {d : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hd0 : ∀ n, 0 ≤ d n) (hd_le : ∀ n, d n ≤ B * spitzerDecaySeq n) :
    let h : ℕ → ℝ := fun n ↦
      ∑ r ∈ Finset.range (n + 1), ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * seqConvPow d r n
    h 0 = 1 ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * spitzerDecaySeq n) ∧
      Summable (fun n ↦ |h n|) ∧
      ∀ z : ℝ, |z| ≤ 1 → ∑' n : ℕ, h n * z ^ n = Real.exp (-(∑' j : ℕ, d j * z ^ j)) := by
  intro h
  have hd_zero : d 0 = 0 := le_antisymm (by simpa [spitzerDecaySeq] using hd_le 0) (hd0 0)
  have hh0 : h 0 = 1 := by simp [h, seqConvPow]
  let K : ℝ := 4 * √2 * ∑' j, spitzerDecaySeq j
  have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (tsum_nonneg spitzerDecaySeq_nonneg)
  let C : ℝ := B * Real.exp (B * K)
  have hC_nn : 0 ≤ C := by positivity
  have hh_bd : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * spitzerDecaySeq n := fun n hn ↦ by
    have hr0 : ((-1 : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ)) * seqConvPow d 0 n = 0 := by
      have hn0 : n ≠ 0 := by omega
      simp [seqConvPow, hn0]
    have hsum_abs : |h n| ≤ ∑ r ∈ Finset.range n,
        (B ^ (r + 1) * K ^ r / ((r + 1).factorial : ℝ)) * spitzerDecaySeq n := by
      dsimp only [h]
      rw [Finset.sum_range_succ', hr0, add_zero]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
        abs_of_nonneg (seqConvPow_nonneg hd0 (r + 1) n)]
      have hbd := seqConvPow_le_of_le_spitzerDecaySeq hB hd0 hd_le (r + 1) (Nat.succ_pos r) n
      simp only [Nat.add_sub_cancel] at hbd
      calc (1 / ((r + 1).factorial : ℝ)) * seqConvPow d (r + 1) n
          ≤ (1 / ((r + 1).factorial : ℝ)) * (B ^ (r + 1) * K ^ r * spitzerDecaySeq n) := by gcongr
        _ = (B ^ (r + 1) * K ^ r / ((r + 1).factorial : ℝ)) * spitzerDecaySeq n := by ring
    refine hsum_abs.trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (spitzerDecaySeq_nonneg n)
    have hfac : ∀ r : ℕ, (r.factorial : ℝ) ≤ ((r + 1).factorial : ℝ) := fun r ↦ by
      exact_mod_cast Nat.factorial_le (Nat.le_succ r)
    have hle_exp : ∑ r ∈ Finset.range n, B ^ (r + 1) * K ^ r / ((r + 1).factorial : ℝ) ≤
        B * ∑ r ∈ Finset.range n, (B * K) ^ r / (r.factorial : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [show B ^ (r + 1) * K ^ r = B * (B * K) ^ r by rw [mul_pow, pow_succ']; ring,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg hB hK_nn) r)
          (Nat.cast_pos.mpr (Nat.factorial_pos r)) (hfac r)) hB
    refine hle_exp.trans (mul_le_mul_of_nonneg_left ?_ hB)
    have hexp_sum : HasSum (fun r : ℕ ↦ (B * K) ^ r / (r.factorial : ℝ)) (Real.exp (B * K)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (B * K)
    exact hexp_sum.summable.sum_le_tsum (Finset.range n)
      (fun _ _ ↦ by positivity) |>.trans_eq hexp_sum.tsum_eq
  have hh_summable : Summable (fun n ↦ |h n|) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun n ↦ hh_bd (n + 1) (Nat.succ_pos n))
      (((summable_nat_add_iff 1).mpr summable_spitzerDecaySeq).mul_left C)
  refine ⟨hh0, ⟨C, hC_nn, hh_bd⟩, hh_summable, fun z hz ↦ ?_⟩
  let g : ℕ → ℕ → ℝ := fun r n ↦
    ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * seqConvPow d r n * z ^ n
  have hterm_bd : ∀ (r n : ℕ), ‖g (r + 1) n‖ ≤
      (B ^ (r + 1) * K ^ r / ((r + 1).factorial : ℝ)) * spitzerDecaySeq n := fun r n ↦ by
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
      abs_of_nonneg (seqConvPow_nonneg hd0 (r + 1) n), abs_pow]
    have hbd := seqConvPow_le_of_le_spitzerDecaySeq hB hd0 hd_le (r + 1) (Nat.succ_pos r) n
    simp only [Nat.add_sub_cancel] at hbd
    have h1 : (1 / ((r + 1).factorial : ℝ)) * seqConvPow d (r + 1) n ≤
        (1 / ((r + 1).factorial : ℝ)) * (B ^ (r + 1) * K ^ r * spitzerDecaySeq n) :=
      mul_le_mul_of_nonneg_left hbd (by positivity)
    have h2 : 0 ≤ (1 / ((r + 1).factorial : ℝ)) * (B ^ (r + 1) * K ^ r * spitzerDecaySeq n) :=
      mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (pow_nonneg hB _) (pow_nonneg hK_nn _))
        (spitzerDecaySeq_nonneg n))
    calc (1 / ((r + 1).factorial : ℝ)) * seqConvPow d (r + 1) n * |z| ^ n
        ≤ ((1 / ((r + 1).factorial : ℝ)) * (B ^ (r + 1) * K ^ r * spitzerDecaySeq n)) * 1 :=
          mul_le_mul h1 (pow_le_one₀ (abs_nonneg z) hz) (pow_nonneg (abs_nonneg z) n) h2
      _ = B ^ (r + 1) * K ^ r / ((r + 1).factorial : ℝ) * spitzerDecaySeq n := by ring
  have hg_sum : Summable (Function.uncurry g) := by
    refine Summable.of_norm ?_
    have hrow : ∀ r : ℕ, Summable (fun n : ℕ ↦ ‖g r n‖) := fun r ↦ by
      rcases r with _ | r
      · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
        have hn0 : n ≠ 0 := by simpa using hn
        simp [g, seqConvPow, hn0]
      · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_bd r)
          (summable_spitzerDecaySeq.mul_left _)
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hrow, ?_⟩
    rw [← summable_nat_add_iff 1]
    have hexp_sum : Summable (fun r : ℕ ↦ (B * K) ^ r / (r.factorial : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp (B * K)).summable
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (hexp_sum.mul_left (B * ∑' j, spitzerDecaySeq j))
    have hfac : (r.factorial : ℝ) ≤ ((r + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ r)
    have hle_row : ∑' n, ‖g (r + 1) n‖ ≤
        (B ^ (r + 1) * K ^ r / ((r + 1).factorial : ℝ)) * ∑' j, spitzerDecaySeq j := by
      rw [← tsum_mul_left]
      exact (hrow (r + 1)).tsum_le_tsum (hterm_bd r) (summable_spitzerDecaySeq.mul_left _)
    refine hle_row.trans ?_
    rw [show B ^ (r + 1) * K ^ r = B * (B * K) ^ r by rw [mul_pow, pow_succ']; ring]
    have hdiv : B * (B * K) ^ r / ((r + 1).factorial : ℝ) ≤
        B * ((B * K) ^ r / (r.factorial : ℝ)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg hB hK_nn) r)
          (Nat.cast_pos.mpr (Nat.factorial_pos r)) hfac) hB
    calc B * (B * K) ^ r / ((r + 1).factorial : ℝ) * ∑' j, spitzerDecaySeq j
        ≤ B * ((B * K) ^ r / (r.factorial : ℝ)) * ∑' j, spitzerDecaySeq j :=
          mul_le_mul_of_nonneg_right hdiv (tsum_nonneg spitzerDecaySeq_nonneg)
      _ = B * (∑' j, spitzerDecaySeq j) * ((B * K) ^ r / (r.factorial : ℝ)) := by ring
  have hcomm := hg_sum.tsum_comm
  have hlhs : ∑' n : ℕ, ∑' r : ℕ, g r n = ∑' n : ℕ, h n * z ^ n := by
    refine tsum_congr fun n ↦ ?_
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun r hr ↦ by
      have hnr : n < r := by simp only [Finset.mem_range] at hr; omega
      simp [g, seqConvPow_zero_of_lt hd_zero hnr]]
    simp [g, h, Finset.sum_mul]
  have hrhs : ∑' r : ℕ, ∑' n : ℕ, g r n = Real.exp (-(∑' j : ℕ, d j * z ^ j)) := by
    have hinner : ∀ r : ℕ, ∑' n : ℕ, g r n =
        (-(∑' j : ℕ, d j * z ^ j)) ^ r / (r.factorial : ℝ) := fun r ↦ by
      have hpull : (fun n : ℕ ↦ g r n) = fun n ↦
          ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * (seqConvPow d r n * z ^ n) := by
        ext n; dsimp [g]; ring
      rw [hpull, tsum_mul_left, tsum_seqConvPow_mul_pow hB hd0 hd_le hz r, neg_eq_neg_one_mul,
        mul_pow]; ring
    simp_rw [hinner]
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (-(∑' j : ℕ, d j * z ^ j))).tsum_eq
  rw [← hlhs, hcomm, hrhs]

end DiscreteConvolution

end ProbabilityTheory
