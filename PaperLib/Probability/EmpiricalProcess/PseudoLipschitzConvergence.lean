module

public import PaperLib.MeasureTheory.Function.PseudoLipschitz
public import PaperLib.Probability.FunctionalLimit.AsymptoticEquivalence
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Pseudo-Lipschitz Empirical Convergence, Subset Stability, and Weak LLN

This module extends `PaperLib.MeasureTheory.Function.PseudoLipschitz` with uniform empirical
moment boundedness (`MeasureTheory.IsUniformEmpMomentBounded`), empirical-average stability over
growing index subsets `S n ⊆ Fin (N n)`, bridges to `MeasureTheory.ApproxEquivInProb`, Hamming
convergence from `L²` closeness and vanishing boundary measure, weak laws of large numbers for
`iIndepFun` subset arrays, and a sharpness counterexample without empirical moment bounds.

## Main declarations

- `MeasureTheory.IsUniformEmpMomentBounded`: empirical `p`-th moment boundedness in probability
  for all orders `p : ℕ` over subsets `S n ⊆ Fin (N n)`, with `_def`, `_iff`, `univ`,
  `of_subset_ratio`, algebraic closure, and `L^p`-difference transfer lemmas.
- `MeasureTheory.tendstoInMeasure_empiricalAvg_subset_sub_of_isPseudoLipschitz`,
  `MeasureTheory.tendstoInMeasure_empiricalAvg_subset_sub_of_isPseudoLipschitzFiniteOrder`,
  `MeasureTheory.tendstoInMeasure_empiricalAvg_subset_prod_sub_of_isPseudoLipschitz`,
  `MeasureTheory.tendstoInMeasure_empiricalAvg_subset_prod_sub_of_isPseudoLipschitzFiniteOrder`:
  subset empirical-average stability for pseudo-Lipschitz and finite-discrete × normed observables.
- `MeasureTheory.tendstoInMeasure_subset_filter_norm_ge_zero`,
  `MeasureTheory.tendstoInMeasure_subset_filter_of_margin_bound`: normalized Hamming convergence
  from empirical `L²` closeness and vanishing boundary measure.
- `MeasureTheory.tendstoInMeasure_empiricalAvg_sub_of_approxEquivInProb`,
  `MeasureTheory.tendstoInMeasure_empiricalAvg_sub_of_approxEquivInProb_of_finiteOrder`,
  `MeasureTheory.tendstoInMeasure_empiricalAvg_subset_sub_of_approxEquivInProb`,
  `MeasureTheory.tendstoInMeasure_empiricalAvg_prod_sub_of_approxEquivInProb`,
  `MeasureTheory.tendstoInMeasure_empiricalAvg_prod_sub_of_approxEquivInProb_of_finiteOrder`,
  `MeasureTheory.tendstoInMeasure_empiricalAvg_subset_prod_sub_of_approxEquivInProb`,
  `MeasureTheory.tendstoInMeasure_integral_empiricalFiniteMeasure_sub_of_approxEquivInProb`:
  stability of row-wise empirical averages and empirical finite-measure integrals under
  `MeasureTheory.ApproxEquivInProb`.
- `MeasureTheory.tendstoInMeasure_subset_avg_iIndepFun`,
  `MeasureTheory.isUniformEmpMomentBounded_of_iIndepFun`,
  `MeasureTheory.IsPseudoLipschitz.memLp_two`,
  `MeasureTheory.tendstoInMeasure_subset_avg_iIndepFun_of_isPseudoLipschitz`,
  `MeasureTheory.tendstoInMeasure_subset_avg_iIndepFun_of_isPseudoLipschitzFiniteOrder`,
  `MeasureTheory.tendstoInMeasure_subset_avg_iIndepFun_prod_of_isPseudoLipschitz`:
  subset weak LLN and uniform empirical moment boundedness for `iIndepFun` arrays.
- `MeasureTheory.exists_not_tendstoInMeasure_empiricalAvg_sq_without_moment_bound`: sharpness
  counterexample showing `ApproxEquivInProb` alone does not suffice without moment bounds.
-/

public section

open Filter Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace MeasureTheory

/-! ### Private Algebraic and Measure-Theoretic Helpers -/

private lemma tendstoInMeasure_abs_zero_iff' {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f : ι → Ω → ℝ} {l : Filter ι} :
    TendstoInMeasure P (fun n ω ↦ |f n ω|) l 0 ↔ TendstoInMeasure P f l 0 := by
  simp only [tendstoInMeasure_iff_norm, Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_abs]

private lemma tendstoInMeasure_zero_of_eventually_nonneg_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter ι} {f g : ι → Ω → ℝ} (hg : TendstoInMeasure P g l 0) (C : ℝ)
    (hC : 0 ≤ C) (hle : ∀ᶠ n in l, ∀ ω, 0 ≤ f n ω ∧ f n ω ≤ C * g n ω) :
    TendstoInMeasure P f l 0 := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  intro ε hε
  by_cases hC0 : C = 0
  · subst hC0
    refine tendsto_const_nhds.congr' (EventuallyEq.symm (hle.mono fun n hn ↦ ?_))
    have hempty : {ω | ε ≤ ‖f n ω - (0 : Ω → ℝ) ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Set.mem_empty_iff_false, iff_false,
        not_le]
      have h0 : f n ω = 0 := le_antisymm (by simpa using (hn ω).2) (hn ω).1
      simpa [h0] using hε
    dsimp only
    rw [hempty, measure_empty]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hg (ε / C) (div_pos hε hCpos)) (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hle] with n hn
    refine measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
    obtain ⟨hf_nn, hf_le⟩ := hn ω
    rw [abs_of_nonneg hf_nn] at hω
    have hg_nn : 0 ≤ g n ω := by nlinarith
    rw [abs_of_nonneg hg_nn]
    exact (div_le_iff₀' hCpos).mpr (hω.trans hf_le)

private lemma add_pow_le_two_pow_mul_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by
    have := le_max_left a b
    have := le_max_right a b
    linarith
  have h3 : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha p]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb p]
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := pow_le_pow_left₀ (add_nonneg ha hb) h1 p
    _ = 2 ^ p * (max a b) ^ p := mul_pow 2 (max a b) p
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left h3 (by positivity)

private lemma tendsto_add_two_zero_ennreal {ι : Type*} {l : Filter ι} {f₁ f₂ f : ι → ℝ≥0∞}
    (h1 : Tendsto f₁ l (𝓝 0)) (h2 : Tendsto f₂ l (𝓝 0))
    (hle : ∀ᶠ n in l, f n ≤ f₁ n + f₂ n) : Tendsto f l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using h1.add h2) (Eventually.of_forall fun _ ↦ zero_le) hle

private lemma subset_avg_le_ratio_mul {N : ℕ} {S T : Finset (Fin N)} (hST : S ⊆ T) {C : ℝ}
    (hC : 0 < C) (hcard : (T.card : ℝ) ≤ C * (S.card : ℝ)) {f : Fin N → ℝ}
    (hf : ∀ i ∈ T, 0 ≤ f i) :
    (S.card : ℝ)⁻¹ * ∑ i ∈ S, f i ≤ C * ((T.card : ℝ)⁻¹ * ∑ i ∈ T, f i) := by
  by_cases hS0 : S.card = 0
  · rw [Finset.card_eq_zero.mp hS0, Finset.sum_empty, mul_zero]
    exact mul_nonneg hC.le (mul_nonneg (by positivity) (Finset.sum_nonneg hf))
  · have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
    have hTpos : (0 : ℝ) < (T.card : ℝ) :=
      lt_of_lt_of_le hSpos (by exact_mod_cast Finset.card_le_card hST)
    have hsum : ∑ i ∈ S, f i ≤ ∑ i ∈ T, f i :=
      Finset.sum_le_sum_of_subset_of_nonneg hST fun i hi _ ↦ hf i hi
    have hinv : (S.card : ℝ)⁻¹ ≤ C * (T.card : ℝ)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hSpos]
      calc (1 : ℝ) = (T.card : ℝ) * (T.card : ℝ)⁻¹ := (mul_inv_cancel₀ hTpos.ne').symm
        _ ≤ (C * (S.card : ℝ)) * (T.card : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = C * (T.card : ℝ)⁻¹ * (S.card : ℝ) := by ring
    calc (S.card : ℝ)⁻¹ * ∑ i ∈ S, f i
        ≤ (C * (T.card : ℝ)⁻¹) * ∑ i ∈ S, f i :=
          mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg fun i hi ↦ hf i (hST hi))
      _ ≤ (C * (T.card : ℝ)⁻¹) * ∑ i ∈ T, f i :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C * ((T.card : ℝ)⁻¹ * ∑ i ∈ T, f i) := by ring

private lemma tendsto_one_le_of_tendstoInMeasure_nonneg {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter ι} {f : ι → Ω → ℝ} (hf_nn : ∀ n ω, 0 ≤ f n ω)
    (hf : TendstoInMeasure P f l 0) :
    Tendsto (fun n ↦ P {ω | 1 ≤ f n ω}) l (𝓝 0) := by
  refine ((tendstoInMeasure_iff_norm.mp hf) 1 zero_lt_one).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_of_nonneg (hf_nn n ω)]

private lemma sum_equiv_finset {N : ℕ} {S : Finset (Fin N)} {α : Type*} [AddCommMonoid α]
    (g : Fin N → α) :
    ∑ j : Fin S.card, g ((S.equivFin.symm j).1) = ∑ i ∈ S, g i := by
  refine Finset.sum_bij (fun j _ ↦ (S.equivFin.symm j).1) (fun j _ ↦ (S.equivFin.symm j).2)
    (fun j₁ _ j₂ _ h ↦ S.equivFin.symm.injective (Subtype.ext h)) ?_ (fun _ _ ↦ rfl)
  intro i hi
  exact ⟨S.equivFin ⟨i, hi⟩, Finset.mem_univ _,
    congrArg Subtype.val (S.equivFin.symm_apply_apply _)⟩

/-! ### Uniform Empirical Moment Boundedness -/

section MomentBounded

/-- A family `X : (n : ι) → Fin (N n) → Ω → E` has *uniformly bounded empirical moments in
probability* over the subset family `S : (n : ι) → Finset (Fin (N n))` along a filter `l` if for
every `p : ℕ`, there exists `B > 0` such that the `P`-measure of the event
`B ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω‖ ^ p` converges to `0` along `l`. -/
def IsUniformEmpMomentBounded {Ω E ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SeminormedAddCommGroup E] (l : Filter ι) {N : ι → ℕ}
    (S : (n : ι) → Finset (Fin (N n))) (X : (n : ι) → Fin (N n) → Ω → E) : Prop :=
  ∀ p : ℕ, ∃ B : ℝ, 0 < B ∧
    Tendsto (fun n ↦ P {ω | B ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω‖ ^ p}) l (𝓝 0)

/-- Definitional equality for `MeasureTheory.IsUniformEmpMomentBounded`. -/
theorem isUniformEmpMomentBounded_def {Ω E ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SeminormedAddCommGroup E] (l : Filter ι) {N : ι → ℕ}
    (S : (n : ι) → Finset (Fin (N n))) (X : (n : ι) → Fin (N n) → Ω → E) :
    IsUniformEmpMomentBounded P l S X =
      ∀ p : ℕ, ∃ B : ℝ, 0 < B ∧
        Tendsto (fun n ↦ P {ω | B ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω‖ ^ p})
          l (𝓝 0) := by rfl

/-- Characterization of `MeasureTheory.IsUniformEmpMomentBounded`. -/
theorem isUniformEmpMomentBounded_iff {Ω E ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SeminormedAddCommGroup E] (l : Filter ι) {N : ι → ℕ}
    (S : (n : ι) → Finset (Fin (N n))) (X : (n : ι) → Fin (N n) → Ω → E) :
    IsUniformEmpMomentBounded P l S X ↔
      ∀ p : ℕ, ∃ B : ℝ, 0 < B ∧
        Tendsto (fun n ↦ P {ω | B ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω‖ ^ p})
          l (𝓝 0) := by rfl

/-- Full-index characterization of `MeasureTheory.IsUniformEmpMomentBounded` when
`S n = Finset.univ`. -/
theorem isUniformEmpMomentBounded_univ_iff {Ω E ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SeminormedAddCommGroup E] (l : Filter ι) {N : ι → ℕ}
    (X : (n : ι) → Fin (N n) → Ω → E) :
    IsUniformEmpMomentBounded P l (fun _ ↦ Finset.univ) X ↔
      ∀ p : ℕ, ∃ B : ℝ, 0 < B ∧
        Tendsto (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω‖ ^ p})
          l (𝓝 0) := by
  simp only [isUniformEmpMomentBounded_iff, Finset.card_univ, Fintype.card_fin]

/-- Constructor for `MeasureTheory.IsUniformEmpMomentBounded` on `S n = Finset.univ`. -/
theorem IsUniformEmpMomentBounded.univ {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ}
    {X : (n : ι) → Fin (N n) → Ω → E}
    (h : ∀ p : ℕ, ∃ B : ℝ, 0 < B ∧
      Tendsto (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω‖ ^ p}) l (𝓝 0)) :
    IsUniformEmpMomentBounded P l (fun _ ↦ Finset.univ) X :=
  (isUniformEmpMomentBounded_univ_iff P l X).mpr h

/-- Extracting the empirical `p`-th moment bound from
`MeasureTheory.IsUniformEmpMomentBounded`. -/
theorem IsUniformEmpMomentBounded.moment_bound {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ}
    {S : (n : ι) → Finset (Fin (N n))} {X : (n : ι) → Fin (N n) → Ω → E}
    (hX : IsUniformEmpMomentBounded P l S X) (p : ℕ) :
    ∃ B : ℝ, 0 < B ∧
      Tendsto (fun n ↦ P {ω | B ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω‖ ^ p})
        l (𝓝 0) :=
  hX p

/-- Extracting the full-index empirical `p`-th moment bound from
`MeasureTheory.IsUniformEmpMomentBounded` on `Finset.univ`. -/
theorem IsUniformEmpMomentBounded.tendsto_univ {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ}
    {X : (n : ι) → Fin (N n) → Ω → E}
    (hX : IsUniformEmpMomentBounded P l (fun _ ↦ Finset.univ) X) (p : ℕ) :
    ∃ B : ℝ, 0 < B ∧
      Tendsto (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖X n i ω‖ ^ p})
        l (𝓝 0) :=
  (isUniformEmpMomentBounded_univ_iff P l X).mp hX p

/-- Restricting uniform empirical moment boundedness from `S n` to subsets `S' n ⊆ S n` whose
cardinality ratio `(S n).card / (S' n).card` is bounded above eventually along `l`. -/
theorem IsUniformEmpMomentBounded.of_subset_ratio {Ω E ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ}
    {S S' : (n : ι) → Finset (Fin (N n))} {X : (n : ι) → Fin (N n) → Ω → E}
    (hX : IsUniformEmpMomentBounded P l S X) (hsub : ∀ᶠ n in l, S' n ⊆ S n)
    (hratio : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, ((S n).card : ℝ) ≤ C * ((S' n).card : ℝ)) :
    IsUniformEmpMomentBounded P l S' X := by
  obtain ⟨C, hC_pos, hC⟩ := hratio
  intro p
  obtain ⟨B, hB_pos, hB⟩ := hX p
  refine ⟨C * B, mul_pos hC_pos hB_pos, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hB (Eventually.of_forall fun _ ↦ zero_le) ?_⟩
  filter_upwards [hsub, hC] with n hn_sub hn_card
  refine measure_mono fun ω (hω : C * B ≤ _) ↦ ?_
  have hle := subset_avg_le_ratio_mul hn_sub hC_pos hn_card
    (fun i _ ↦ pow_nonneg (norm_nonneg (X n i ω)) p)
  exact le_of_mul_le_mul_left (hω.trans hle) hC_pos

/-- Pointwise norm domination on `S n` preserves
`MeasureTheory.IsUniformEmpMomentBounded`. -/
theorem IsUniformEmpMomentBounded.mono_norm {Ω E F ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {l : Filter ι} {N : ι → ℕ}
    {S : (n : ι) → Finset (Fin (N n))} {X : (n : ι) → Fin (N n) → Ω → E}
    {Y : (n : ι) → Fin (N n) → Ω → F} (hX : IsUniformEmpMomentBounded P l S X) {C : ℝ}
    (hC : 0 ≤ C) (hle : ∀ᶠ n in l, ∀ ω, ∀ i ∈ S n, ‖Y n i ω‖ ≤ C * ‖X n i ω‖) :
    IsUniformEmpMomentBounded P l S Y := by
  intro p
  obtain ⟨B, hB_pos, hB⟩ := hX p
  refine ⟨(C ^ p + 1) * B, mul_pos (by positivity) hB_pos,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (Eventually.of_forall fun _ ↦ zero_le) ?_⟩
  filter_upwards [hle] with n hn
  refine measure_mono fun ω (hω : (C ^ p + 1) * B ≤ _) ↦ ?_
  have hsum : ∑ i ∈ S n, ‖Y n i ω‖ ^ p ≤ (C ^ p + 1) * ∑ i ∈ S n, ‖X n i ω‖ ^ p := by
    calc ∑ i ∈ S n, ‖Y n i ω‖ ^ p
        ≤ ∑ i ∈ S n, (C * ‖X n i ω‖) ^ p :=
          Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (norm_nonneg _) (hn ω i hi) p
      _ = C ^ p * ∑ i ∈ S n, ‖X n i ω‖ ^ p := by simp_rw [mul_pow, ← Finset.mul_sum]
      _ ≤ (C ^ p + 1) * ∑ i ∈ S n, ‖X n i ω‖ ^ p :=
          mul_le_mul_of_nonneg_right (by linarith)
            (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) p)
  have havg : ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖Y n i ω‖ ^ p ≤
      (C ^ p + 1) * (((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω‖ ^ p) :=
    (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  exact le_of_mul_le_mul_left (hω.trans havg) (by positivity)

/-- Negation preserves `MeasureTheory.IsUniformEmpMomentBounded`. -/
theorem IsUniformEmpMomentBounded.neg {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ}
    {S : (n : ι) → Finset (Fin (N n))} {X : (n : ι) → Fin (N n) → Ω → E}
    (hX : IsUniformEmpMomentBounded P l S X) :
    IsUniformEmpMomentBounded P l S (fun n i ω ↦ -X n i ω) := by
  simpa only [isUniformEmpMomentBounded_iff, norm_neg] using hX

/-- Pointwise addition preserves `MeasureTheory.IsUniformEmpMomentBounded`. -/
theorem IsUniformEmpMomentBounded.add {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ}
    {S : (n : ι) → Finset (Fin (N n))} {X Y : (n : ι) → Fin (N n) → Ω → E}
    (hX : IsUniformEmpMomentBounded P l S X) (hY : IsUniformEmpMomentBounded P l S Y) :
    IsUniformEmpMomentBounded P l S (fun n i ω ↦ X n i ω + Y n i ω) := by
  intro p
  obtain ⟨BX, hBX_pos, hBX⟩ := hX p
  obtain ⟨BY, hBY_pos, hBY⟩ := hY p
  refine ⟨2 ^ p * (BX + BY), mul_pos (by positivity) (add_pos hBX_pos hBY_pos),
    tendsto_add_two_zero_ennreal hBX hBY (Eventually.of_forall fun n ↦ ?_)⟩
  have hsub :
      {ω | 2 ^ p * (BX + BY) ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω + Y n i ω‖ ^ p} ⊆
      {ω | BX ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω‖ ^ p} ∪
      {ω | BY ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖Y n i ω‖ ^ p} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra hnot
    rw [not_or] at hnot
    push Not at hnot
    have hsum1 : ∑ i ∈ S n, ‖X n i ω + Y n i ω‖ ^ p ≤
        2 ^ p * (∑ i ∈ S n, ‖X n i ω‖ ^ p + ∑ i ∈ S n, ‖Y n i ω‖ ^ p) := by
      calc ∑ i ∈ S n, ‖X n i ω + Y n i ω‖ ^ p
          ≤ ∑ i ∈ S n, 2 ^ p * (‖X n i ω‖ ^ p + ‖Y n i ω‖ ^ p) :=
            Finset.sum_le_sum fun i _ ↦ (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) p).trans
              (add_pow_le_two_pow_mul_add_pow (norm_nonneg _) (norm_nonneg _) p)
        _ = 2 ^ p * (∑ i ∈ S n, ‖X n i ω‖ ^ p + ∑ i ∈ S n, ‖Y n i ω‖ ^ p) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have havg : ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω + Y n i ω‖ ^ p ≤
        2 ^ p * (((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω‖ ^ p +
          ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖Y n i ω‖ ^ p) :=
      (mul_le_mul_of_nonneg_left hsum1 (by positivity)).trans_eq (by ring)
    linarith [mul_lt_mul_of_pos_left (add_lt_add hnot.1 hnot.2) (by positivity : (0 : ℝ) < 2 ^ p)]
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- Pointwise subtraction preserves `MeasureTheory.IsUniformEmpMomentBounded`. -/
theorem IsUniformEmpMomentBounded.sub {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ}
    {S : (n : ι) → Finset (Fin (N n))} {X Y : (n : ι) → Fin (N n) → Ω → E}
    (hX : IsUniformEmpMomentBounded P l S X) (hY : IsUniformEmpMomentBounded P l S Y) :
    IsUniformEmpMomentBounded P l S (fun n i ω ↦ X n i ω - Y n i ω) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Constant scalar multiplication preserves `MeasureTheory.IsUniformEmpMomentBounded`. -/
theorem IsUniformEmpMomentBounded.smul {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {N : ι → ℕ}
    {S : (n : ι) → Finset (Fin (N n))} {X : (n : ι) → Fin (N n) → Ω → E}
    (hX : IsUniformEmpMomentBounded P l S X) (c : ℝ) :
    IsUniformEmpMomentBounded P l S (fun n i ω ↦ c • X n i ω) :=
  hX.mono_norm (norm_nonneg c) (Eventually.of_forall fun _ _ _ _ ↦ (norm_smul c _).le)

/-- Transferring `MeasureTheory.IsUniformEmpMomentBounded` from `Y` to `X` when `X - Y` is also
uniformly empirically moment-bounded. -/
theorem IsUniformEmpMomentBounded.of_sub_bounded {Ω E ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ}
    {S : (n : ι) → Finset (Fin (N n))} {X Y : (n : ι) → Fin (N n) → Ω → E}
    (hY : IsUniformEmpMomentBounded P l S Y)
    (hdiff : IsUniformEmpMomentBounded P l S (fun n i ω ↦ X n i ω - Y n i ω)) :
    IsUniformEmpMomentBounded P l S X := by
  simpa only [sub_add_cancel] using hdiff.add hY

/-- Transferring `MeasureTheory.IsUniformEmpMomentBounded` from `Y` to `X` when all empirical
`p`-th moments of `X - Y` converge to `0` in `P`-measure. -/
theorem IsUniformEmpMomentBounded.of_tendstoInMeasure_sub_pow {Ω E ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ}
    {S : (n : ι) → Finset (Fin (N n))} {X Y : (n : ι) → Fin (N n) → Ω → E}
    (hY : IsUniformEmpMomentBounded P l S Y)
    (hdiff : ∀ p : ℕ, TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω - Y n i ω‖ ^ p) l 0) :
    IsUniformEmpMomentBounded P l S X :=
  hY.of_sub_bounded fun p ↦ ⟨1, zero_lt_one, tendsto_one_le_of_tendstoInMeasure_nonneg
    (fun n ω ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) p))
    (hdiff p)⟩

/-- Empirical `L²` convergence in probability transfers second-moment boundedness in probability
from `Y` to `X` on `S n`. -/
theorem tendsto_empiricalAvg_sq_bound_of_tendstoInMeasure_sq {Ω E ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ}
    {S : (n : ι) → Finset (Fin (N n))} {X Y : (n : ι) → Fin (N n) → Ω → E}
    (hXY : TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω - Y n i ω‖ ^ 2) l 0)
    (hY : ∃ B > 0,
      Tendsto (fun n ↦ P {ω | B ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖Y n i ω‖ ^ 2}) l (𝓝 0)) :
    ∃ B' > 0,
      Tendsto (fun n ↦ P {ω | B' ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω‖ ^ 2}) l (𝓝 0) := by
  obtain ⟨B, hB_pos, hB⟩ := hY
  have hXY1 : Tendsto
      (fun n ↦ P {ω | 1 ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω - Y n i ω‖ ^ 2}) l (𝓝 0) :=
    tendsto_one_le_of_tendstoInMeasure_nonneg
      (fun n ω ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hXY
  refine ⟨4 * (1 + B), by positivity,
    tendsto_add_two_zero_ennreal hXY1 hB (Eventually.of_forall fun n ↦ ?_)⟩
  have hsub :
      {ω | 4 * (1 + B) ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω‖ ^ 2} ⊆
      {ω | 1 ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω - Y n i ω‖ ^ 2} ∪
      {ω | B ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖Y n i ω‖ ^ 2} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra hnot
    rw [not_or] at hnot
    push Not at hnot
    have hsum1 : ∑ i ∈ S n, ‖X n i ω‖ ^ 2 ≤
        4 * (∑ i ∈ S n, ‖X n i ω - Y n i ω‖ ^ 2 + ∑ i ∈ S n, ‖Y n i ω‖ ^ 2) := by
      calc ∑ i ∈ S n, ‖X n i ω‖ ^ 2
          ≤ ∑ i ∈ S n, 4 * (‖X n i ω - Y n i ω‖ ^ 2 + ‖Y n i ω‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by
            have htri : ‖X n i ω‖ ≤ ‖X n i ω - Y n i ω‖ + ‖Y n i ω‖ := by
              simpa only [sub_add_cancel] using norm_add_le (X n i ω - Y n i ω) (Y n i ω)
            have h2 := add_pow_le_two_pow_mul_add_pow (norm_nonneg (X n i ω - Y n i ω))
              (norm_nonneg (Y n i ω)) 2
            norm_num at h2
            exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans h2
        _ = 4 * (∑ i ∈ S n, ‖X n i ω - Y n i ω‖ ^ 2 + ∑ i ∈ S n, ‖Y n i ω‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have havg : ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω‖ ^ 2 ≤
        4 * (((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω - Y n i ω‖ ^ 2 +
          ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖Y n i ω‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left hsum1 (by positivity)).trans_eq (by ring)
    linarith [hnot.1, hnot.2]
  exact (measure_mono hsub).trans (measure_union_le _ _)

end MomentBounded

/-! ### Subset Empirical-Average Stability and Hamming-Margin Reduction -/

section SubsetStability

/-- **Subset empirical-average stability under `L²` convergence in probability.** For any subset
family `S : (n : ι) → Finset (Fin (N n))`, if the subset mean squared discrepancy converges to `0`
in `P`-measure along `l` and both `X` and `Y` have `P`-stochastically bounded empirical `2k`-th
moments over `S n`, then for every order-`k` pseudo-Lipschitz map `φ : E → ℝ`, the difference of
empirical averages over `S n` converges to `0` in `P`-measure. -/
theorem tendstoInMeasure_empiricalAvg_subset_sub_of_isPseudoLipschitz
    {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SeminormedAddCommGroup E]
    {l : Filter ι} {N : ι → ℕ} {S : (n : ι) → Finset (Fin (N n))}
    {X Y : (n : ι) → Fin (N n) → Ω → E} {φ : E → ℝ} {k : ℕ} (hφ : IsPseudoLipschitz k φ)
    (hXY : TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω - Y n i ω‖ ^ 2) l 0)
    (hX_bd : ∃ B > 0,
      Tendsto (fun n ↦ P {ω | B ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω‖ ^ (2 * k)})
        l (𝓝 0))
    (hY_bd : ∃ B > 0,
      Tendsto (fun n ↦ P {ω | B ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖Y n i ω‖ ^ (2 * k)})
        l (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (X n i ω) -
        ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (Y n i ω)) l 0 := by
  let M : ι → ℕ := fun n ↦ (S n).card
  let e : (n : ι) → Fin (M n) ≃ ↥(S n) := fun n ↦ (S n).equivFin.symm
  let X' : (n : ι) → Fin (M n) → Ω → E := fun n j ω ↦ X n (e n j).1 ω
  let Y' : (n : ι) → Fin (M n) → Ω → E := fun n j ω ↦ Y n (e n j).1 ω
  have hXY' : TendstoInMeasure P
      (fun n ω ↦ (M n : ℝ)⁻¹ * ∑ j : Fin (M n), ‖X' n j ω - Y' n j ω‖ ^ 2) l 0 :=
    hXY.congr_left fun n ↦ Eventually.of_forall fun ω ↦ by
      dsimp only [M, X', Y', e]
      rw [← sum_equiv_finset (S := S n) (fun i ↦ ‖X n i ω - Y n i ω‖ ^ 2)]
  have hX_bd' : ∃ B > 0,
      Tendsto (fun n ↦ P {ω | B ≤ (M n : ℝ)⁻¹ * ∑ j : Fin (M n), ‖X' n j ω‖ ^ (2 * k)})
        l (𝓝 0) := by
    obtain ⟨B, hB_pos, hB⟩ := hX_bd
    refine ⟨B, hB_pos, hB.congr fun n ↦ ?_⟩
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]; dsimp only [M, X', e]
    rw [← sum_equiv_finset (S := S n) (fun i ↦ ‖X n i ω‖ ^ (2 * k))]
  have hY_bd' : ∃ B > 0,
      Tendsto (fun n ↦ P {ω | B ≤ (M n : ℝ)⁻¹ * ∑ j : Fin (M n), ‖Y' n j ω‖ ^ (2 * k)})
        l (𝓝 0) := by
    obtain ⟨B, hB_pos, hB⟩ := hY_bd
    refine ⟨B, hB_pos, hB.congr fun n ↦ ?_⟩
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]; dsimp only [M, Y', e]
    rw [← sum_equiv_finset (S := S n) (fun i ↦ ‖Y n i ω‖ ^ (2 * k))]
  refine ((tendstoInMeasure_abs_zero_iff' P).mp
    (tendstoInMeasure_empiricalAvg_sub_of_isPseudoLipschitz hφ hXY' hX_bd' hY_bd')).congr_left
      fun n ↦ Eventually.of_forall fun ω ↦ ?_
  dsimp only [M, X', Y', e]
  rw [← sum_equiv_finset (S := S n) (fun i ↦ φ (X n i ω)),
    ← sum_equiv_finset (S := S n) (fun i ↦ φ (Y n i ω))]

/-- Finite-order subset empirical-average stability using
`MeasureTheory.IsUniformEmpMomentBounded`. -/
theorem tendstoInMeasure_empiricalAvg_subset_sub_of_isPseudoLipschitzFiniteOrder
    {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SeminormedAddCommGroup E]
    {l : Filter ι} {N : ι → ℕ} {S : (n : ι) → Finset (Fin (N n))}
    {X Y : (n : ι) → Fin (N n) → Ω → E} {φ : E → ℝ} (hφ : IsPseudoLipschitzFiniteOrder φ)
    (hXY : TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω - Y n i ω‖ ^ 2) l 0)
    (hX_bd : IsUniformEmpMomentBounded P l S X) (hY_bd : IsUniformEmpMomentBounded P l S Y) :
    TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (X n i ω) -
        ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (Y n i ω)) l 0 := by
  obtain ⟨k, hfk⟩ := (isPseudoLipschitzFiniteOrder_iff_exists φ).mp hφ
  exact tendstoInMeasure_empiricalAvg_subset_sub_of_isPseudoLipschitz hfk hXY
    (hX_bd (2 * k)) (hY_bd (2 * k))

/-- **Subset paired discrete-normed empirical-average stability under Hamming and `L²` convergence
in probability.** -/
theorem tendstoInMeasure_empiricalAvg_subset_prod_sub_of_isPseudoLipschitz
    {Ω α E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Finite α] [DecidableEq α]
    [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ} {S : (n : ι) → Finset (Fin (N n))}
    {A B : (n : ι) → Fin (N n) → Ω → α} {U V : (n : ι) → Fin (N n) → Ω → E}
    {φ : α × E → ℝ} {k : ℕ} (hφ : ∀ a : α, IsPseudoLipschitz k (fun x ↦ φ (a, x)))
    (hAB : TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ *
        (((S n).filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ)) l 0)
    (hUV : TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖U n i ω - V n i ω‖ ^ 2) l 0)
    (hU_bd : ∃ M > 0,
      Tendsto
        (fun n ↦ P {ω | M ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖U n i ω‖ ^ (2 * (k + 1))})
        l (𝓝 0))
    (hV_bd : ∃ M > 0,
      Tendsto
        (fun n ↦ P {ω | M ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖V n i ω‖ ^ (2 * (k + 1))})
        l (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (A n i ω, U n i ω) -
        ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (B n i ω, V n i ω)) l 0 := by
  let M : ι → ℕ := fun n ↦ (S n).card
  let e : (n : ι) → Fin (M n) ≃ ↥(S n) := fun n ↦ (S n).equivFin.symm
  let A' : (n : ι) → Fin (M n) → Ω → α := fun n j ω ↦ A n (e n j).1 ω
  let B' : (n : ι) → Fin (M n) → Ω → α := fun n j ω ↦ B n (e n j).1 ω
  let U' : (n : ι) → Fin (M n) → Ω → E := fun n j ω ↦ U n (e n j).1 ω
  let V' : (n : ι) → Fin (M n) → Ω → E := fun n j ω ↦ V n (e n j).1 ω
  have hAB' : TendstoInMeasure P
      (fun n ω ↦ (M n : ℝ)⁻¹ *
        ((Finset.univ.filter fun j : Fin (M n) ↦ A' n j ω ≠ B' n j ω).card : ℝ)) l 0 :=
    hAB.congr_left fun n ↦ Eventually.of_forall fun ω ↦ by
      dsimp only [M, A', B', e]
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [← sum_equiv_finset (S := S n) (fun i ↦ if A n i ω ≠ B n i ω then (1 : ℝ) else 0)]
  have hUV' : TendstoInMeasure P
      (fun n ω ↦ (M n : ℝ)⁻¹ * ∑ j : Fin (M n), ‖U' n j ω - V' n j ω‖ ^ 2) l 0 :=
    hUV.congr_left fun n ↦ Eventually.of_forall fun ω ↦ by
      dsimp only [M, U', V', e]
      rw [← sum_equiv_finset (S := S n) (fun i ↦ ‖U n i ω - V n i ω‖ ^ 2)]
  have hU_bd' : ∃ B > 0,
      Tendsto (fun n ↦ P {ω | B ≤ (M n : ℝ)⁻¹ * ∑ j : Fin (M n), ‖U' n j ω‖ ^ (2 * (k + 1))})
        l (𝓝 0) := by
    obtain ⟨B, hB_pos, hB⟩ := hU_bd
    refine ⟨B, hB_pos, hB.congr fun n ↦ ?_⟩
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]; dsimp only [M, U', e]
    rw [← sum_equiv_finset (S := S n) (fun i ↦ ‖U n i ω‖ ^ (2 * (k + 1)))]
  have hV_bd' : ∃ B > 0,
      Tendsto (fun n ↦ P {ω | B ≤ (M n : ℝ)⁻¹ * ∑ j : Fin (M n), ‖V' n j ω‖ ^ (2 * (k + 1))})
        l (𝓝 0) := by
    obtain ⟨B, hB_pos, hB⟩ := hV_bd
    refine ⟨B, hB_pos, hB.congr fun n ↦ ?_⟩
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]; dsimp only [M, V', e]
    rw [← sum_equiv_finset (S := S n) (fun i ↦ ‖V n i ω‖ ^ (2 * (k + 1)))]
  refine ((tendstoInMeasure_abs_zero_iff' P).mp
    (tendstoInMeasure_empiricalAvg_prod_sub_of_isPseudoLipschitz
      hφ hAB' hUV' hU_bd' hV_bd')).congr_left fun n ↦ Eventually.of_forall fun ω ↦ ?_
  dsimp only [M, A', B', U', V', e]
  rw [← sum_equiv_finset (S := S n) (fun i ↦ φ (A n i ω, U n i ω)),
    ← sum_equiv_finset (S := S n) (fun i ↦ φ (B n i ω, V n i ω))]

/-- Finite-order subset paired discrete-normed empirical-average stability using
`MeasureTheory.IsUniformEmpMomentBounded`. -/
theorem tendstoInMeasure_empiricalAvg_subset_prod_sub_of_isPseudoLipschitzFiniteOrder
    {Ω α E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Finite α] [DecidableEq α]
    [SeminormedAddCommGroup E] {l : Filter ι} {N : ι → ℕ} {S : (n : ι) → Finset (Fin (N n))}
    {A B : (n : ι) → Fin (N n) → Ω → α} {U V : (n : ι) → Fin (N n) → Ω → E} {φ : α × E → ℝ}
    (hφ : ∀ a : α, IsPseudoLipschitzFiniteOrder (fun x ↦ φ (a, x)))
    (hAB : TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ *
        (((S n).filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ)) l 0)
    (hUV : TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖U n i ω - V n i ω‖ ^ 2) l 0)
    (hU_bd : IsUniformEmpMomentBounded P l S U) (hV_bd : IsUniformEmpMomentBounded P l S V) :
    TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (A n i ω, U n i ω) -
        ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (B n i ω, V n i ω)) l 0 := by
  obtain ⟨k, L, hL, hb⟩ := IsPseudoLipschitzFiniteOrder.exists_uniform_bound_of_finite hφ
  have hφk : ∀ a : α, IsPseudoLipschitz k (fun x ↦ φ (a, x)) := fun a ↦
    (isPseudoLipschitz_iff k _).mpr ⟨L, hL, fun x y ↦ hb a x y⟩
  exact tendstoInMeasure_empiricalAvg_subset_prod_sub_of_isPseudoLipschitz hφk hAB hUV
    (hU_bd (2 * (k + 1))) (hV_bd (2 * (k + 1)))

/-- **Markov bound for empirical large-deviation counts.** If the subset average squared
discrepancy converges to `0` in `P`-measure along `l`, then for every `δ > 0`, the fraction of
indices `i ∈ S n` with `δ ≤ ‖X n i ω - Y n i ω‖` converges to `0` in `P`-measure. -/
theorem tendstoInMeasure_subset_filter_norm_ge_zero
    {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SeminormedAddCommGroup E]
    {l : Filter ι} {N : ι → ℕ} {S : (n : ι) → Finset (Fin (N n))}
    {X Y : (n : ι) → Fin (N n) → Ω → E}
    (hXY : TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖X n i ω - Y n i ω‖ ^ 2) l 0)
    {δ : ℝ} (hδ : 0 < δ) :
    TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ *
        (((S n).filter fun i : Fin (N n) ↦ δ ≤ ‖X n i ω - Y n i ω‖).card : ℝ)) l 0 := by
  refine tendstoInMeasure_zero_of_eventually_nonneg_le hXY (δ ^ 2)⁻¹ (by positivity)
    (Eventually.of_forall fun n ω ↦ ⟨mul_nonneg (by positivity) (Nat.cast_nonneg _), ?_⟩)
  have hcard_sq :
      δ ^ 2 * (((S n).filter fun i : Fin (N n) ↦ δ ≤ ‖X n i ω - Y n i ω‖).card : ℝ) ≤
        ∑ i ∈ S n, ‖X n i ω - Y n i ω‖ ^ 2 := by
    calc δ ^ 2 * (((S n).filter fun i : Fin (N n) ↦ δ ≤ ‖X n i ω - Y n i ω‖).card : ℝ)
        = ∑ _i ∈ (S n).filter (fun i ↦ δ ≤ ‖X n i ω - Y n i ω‖), δ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ (S n).filter (fun i ↦ δ ≤ ‖X n i ω - Y n i ω‖), ‖X n i ω - Y n i ω‖ ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ hδ.le (Finset.mem_filter.mp hi).2 2
      _ ≤ ∑ i ∈ S n, ‖X n i ω - Y n i ω‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hmul : (((S n).filter fun i : Fin (N n) ↦ δ ≤ ‖X n i ω - Y n i ω‖).card : ℝ) ≤
      (δ ^ 2)⁻¹ * ∑ i ∈ S n, ‖X n i ω - Y n i ω‖ ^ 2 := by
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    rw [← inv_mul_cancel_left₀ hδ2.ne'
      (((S n).filter fun i : Fin (N n) ↦ δ ≤ ‖X n i ω - Y n i ω‖).card : ℝ)]
    exact mul_le_mul_of_nonneg_left hcard_sq (by positivity)
  exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq (by ring)

/-- **Hamming convergence from `L²` discrepancy and vanishing boundary measure.** Suppose
`Y n i` has identical law `μ` under `P` for every `i ∈ S n` (no independence is required), `U`
and `V` are empirically `L²`-close over `S n`, and for every `m : ℕ` there exist `δ > 0` and a
measurable set `D m` with `μ (D m) → 0` such that every bad coordinate `i ∈ S n` satisfies either
`δ ≤ ‖U n i ω - V n i ω‖` or `Y n i ω ∈ D m`. Then the normalized count of bad coordinates in
`S n` converges to `0` in `P`-measure. -/
theorem tendstoInMeasure_subset_filter_of_margin_bound
    {Ω E F ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SeminormedAddCommGroup E]
    [MeasurableSpace F] {μ : Measure F} {l : Filter ι} {N : ι → ℕ}
    {S : (n : ι) → Finset (Fin (N n))} {U V : (n : ι) → Fin (N n) → Ω → E}
    {Y : (n : ι) → Fin (N n) → Ω → F} {D : ℕ → Set F}
    (hlaw : ∀ n, ∀ i ∈ S n, ProbabilityTheory.HasLaw (Y n i) μ P)
    (hD_meas : ∀ m : ℕ, MeasurableSet (D m)) (hD_lim : Tendsto (fun m ↦ μ (D m)) atTop (𝓝 0))
    (Bad : (n : ι) → Fin (N n) → Ω → Prop) [∀ n ω, DecidablePred (Bad n · ω)]
    (hUV : TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖U n i ω - V n i ω‖ ^ 2) l 0)
    (hsplit : ∀ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ i ∈ S n, ∀ ω,
      Bad n i ω → δ ≤ ‖U n i ω - V n i ω‖ ∨ Y n i ω ∈ D m) :
    TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ *
        (((S n).filter fun i : Fin (N n) ↦ Bad n i ω).card : ℝ)) l 0 := by
  classical
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  have hτ2 : 0 < τ / 2 := ENNReal.half_pos hτ.ne'
  have hε2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  have hdiv_lim : Tendsto (fun m ↦ μ (D m) / ENNReal.ofReal (ε / 2)) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const hD_lim (Or.inr hε2_pos.ne')
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds_zero.mp hdiv_lim) (τ / 2) hτ2).exists
  obtain ⟨δ, hδ_pos, hm_split⟩ := hsplit m
  have hnorm_lim := tendstoInMeasure_iff_norm.mp
    (tendstoInMeasure_subset_filter_norm_ge_zero hUV hδ_pos) (ε / 2) (half_pos hε)
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp hnorm_lim) (τ / 2) hτ2] with n hn
  have hmarkov :
      P {ω | ε / 2 ≤ ((S n).card : ℝ)⁻¹ *
        (((S n).filter fun i : Fin (N n) ↦ Y n i ω ∈ D m).card : ℝ)} ≤
      μ (D m) / ENNReal.ofReal (ε / 2) := by
    let indF : F → ℝ≥0∞ := (D m).indicator (1 : F → ℝ≥0∞)
    let g : Ω → ℝ≥0∞ := fun ω ↦ (((S n).card : ℕ) : ℝ≥0∞)⁻¹ * ∑ i ∈ S n, indF (Y n i ω)
    have hind_meas : Measurable indF := measurable_const.indicator (hD_meas m)
    have hg_meas : AEMeasurable g P := AEMeasurable.const_mul
      (Finset.aemeasurable_fun_sum (S n) fun i hi ↦
        hind_meas.comp_aemeasurable (hlaw n i hi).aemeasurable) _
    have hg_lint : ∫⁻ ω, g ω ∂P ≤ μ (D m) := by
      by_cases hc : (S n).card = 0
      · have hS0 : S n = ∅ := Finset.card_eq_zero.mp hc
        have hg0 : g = 0 := by ext ω; simp [g, hS0]
        simp [hg0]
      · have hne0 : ((S n).card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hc
        have hterm : ∀ i ∈ S n, ∫⁻ ω, indF (Y n i ω) ∂P = μ (D m) := fun i hi ↦ by
          rw [(hlaw n i hi).lintegral_comp hind_meas.aemeasurable]
          simp [indF, lintegral_indicator (hD_meas m)]
        have hsum_lint :
            ∫⁻ ω, (∑ i ∈ S n, indF (Y n i ω)) ∂P = ∑ i ∈ S n, ∫⁻ ω, indF (Y n i ω) ∂P :=
          lintegral_finsetSum' (S n) fun i hi ↦
            hind_meas.comp_aemeasurable (hlaw n i hi).aemeasurable
        dsimp only [g]
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hne0), hsum_lint,
          Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _), one_mul]
    have hsub_ev :
        {ω | ε / 2 ≤ ((S n).card : ℝ)⁻¹ *
          (((S n).filter fun i : Fin (N n) ↦ Y n i ω ∈ D m).card : ℝ)} ⊆
        {ω | ENNReal.ofReal (ε / 2) ≤ g ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      refine (ENNReal.ofReal_le_ofReal hω).trans_eq ?_
      by_cases hc : (S n).card = 0
      · exfalso
        have h0 : ((S n).card : ℝ)⁻¹ *
            (((S n).filter fun i : Fin (N n) ↦ Y n i ω ∈ D m).card : ℝ) = 0 := by simp [hc]
        linarith [half_pos hε]
      · have hcpos : (0 : ℝ) < ((S n).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hcpos,
          ENNReal.ofReal_natCast, Finset.card_filter]
        have hsum_eq : (((∑ i ∈ S n, if Y n i ω ∈ D m then 1 else 0 : ℕ) : ℝ)) =
            ∑ i ∈ S n, (if Y n i ω ∈ D m then (1 : ℝ) else 0) := by push_cast; rfl
        rw [hsum_eq, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num)]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hmem : Y n i ω ∈ D m <;> simp [indF, hmem]
    exact (measure_mono hsub_ev).trans
      ((meas_ge_le_lintegral_div hg_meas hε2_pos.ne' ENNReal.ofReal_ne_top).trans
        (ENNReal.div_le_div_right hg_lint _))
  have hsub :
      {ω | ε ≤ ‖((S n).card : ℝ)⁻¹ *
        (((S n).filter fun i : Fin (N n) ↦ Bad n i ω).card : ℝ) - (0 : Ω → ℝ) ω‖} ⊆
      {ω | ε / 2 ≤ ‖((S n).card : ℝ)⁻¹ *
        (((S n).filter fun i : Fin (N n) ↦ δ ≤ ‖U n i ω - V n i ω‖).card : ℝ) -
        (0 : Ω → ℝ) ω‖} ∪
      {ω | ε / 2 ≤ ((S n).card : ℝ)⁻¹ *
        (((S n).filter fun i : Fin (N n) ↦ Y n i ω ∈ D m).card : ℝ)} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
    by_contra hnot
    rw [not_or] at hnot
    push Not at hnot
    rw [abs_of_nonneg (by positivity)] at hω hnot
    have hfilt : (S n).filter (fun i ↦ Bad n i ω) ⊆
        (S n).filter (fun i ↦ δ ≤ ‖U n i ω - V n i ω‖) ∪
        (S n).filter (fun i ↦ Y n i ω ∈ D m) := by
      intro i hi
      obtain ⟨hiS, hiB⟩ := Finset.mem_filter.mp hi
      rcases hm_split n i hiS ω hiB with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiS, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiS, h2⟩)
    have hcard_le : (((S n).filter fun i ↦ Bad n i ω).card : ℝ) ≤
        (((S n).filter fun i ↦ δ ≤ ‖U n i ω - V n i ω‖).card : ℝ) +
        (((S n).filter fun i ↦ Y n i ω ∈ D m).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hfilt).trans (Finset.card_union_le _ _)
    have havg_le : ((S n).card : ℝ)⁻¹ * (((S n).filter fun i ↦ Bad n i ω).card : ℝ) ≤
        ((S n).card : ℝ)⁻¹ * (((S n).filter fun i ↦ δ ≤ ‖U n i ω - V n i ω‖).card : ℝ) +
        ((S n).card : ℝ)⁻¹ * (((S n).filter fun i ↦ Y n i ω ∈ D m).card : ℝ) :=
      (mul_le_mul_of_nonneg_left hcard_le (by positivity)).trans_eq (by ring)
    linarith [hnot.1, hnot.2]
  calc P {ω | ε ≤ ‖((S n).card : ℝ)⁻¹ *
        (((S n).filter fun i : Fin (N n) ↦ Bad n i ω).card : ℝ) - (0 : Ω → ℝ) ω‖}
      ≤ P {ω | ε / 2 ≤ ‖((S n).card : ℝ)⁻¹ *
          (((S n).filter fun i : Fin (N n) ↦ δ ≤ ‖U n i ω - V n i ω‖).card : ℝ) -
          (0 : Ω → ℝ) ω‖} +
        P {ω | ε / 2 ≤ ((S n).card : ℝ)⁻¹ *
          (((S n).filter fun i : Fin (N n) ↦ Y n i ω ∈ D m).card : ℝ)} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ P {ω | ε / 2 ≤ ‖((S n).card : ℝ)⁻¹ *
          (((S n).filter fun i : Fin (N n) ↦ δ ≤ ‖U n i ω - V n i ω‖).card : ℝ) -
          (0 : Ω → ℝ) ω‖} +
        μ (D m) / ENNReal.ofReal (ε / 2) := add_le_add le_rfl hmarkov
    _ ≤ τ / 2 + τ / 2 := add_le_add hn hm
    _ = τ := ENNReal.add_halves τ

end SubsetStability

/-! ### Bridges to `MeasureTheory.ApproxEquivInProb` -/

section ApproxEquivBridges

private lemma matrixFrobeniusSq_sub_eq_sum_norm_sq {N : ℕ} {p : Type*} [Fintype p]
    (A B : Matrix (Fin N) p ℝ) :
    matrixFrobeniusSq (A - B) = ∑ i : Fin N, ‖WithLp.toLp 2 (A i) - WithLp.toLp 2 (B i)‖ ^ 2 := by
  rw [matrixFrobeniusSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : WithLp.toLp 2 ((A - B) i) = WithLp.toLp 2 (A i) - WithLp.toLp 2 (B i) := rfl
  rw [← hsub, PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

private lemma tendstoInMeasure_row_sq_of_approxEquivInProb
    {Ω p : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype p] {N : ℕ → ℕ}
    {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ} (hXY : ApproxEquivInProb P X Y) :
    TendstoInMeasure P (fun n ω ↦ (N n : ℝ)⁻¹ *
      ∑ i : Fin (N n), ‖WithLp.toLp 2 (X n ω i) - WithLp.toLp 2 (Y n ω i)‖ ^ 2) atTop 0 :=
  (approxEquivInProb_iff_sq P X Y).mp hXY |>.congr_left fun n ↦
    Eventually.of_forall fun ω ↦ by rw [matrixFrobeniusSq_sub_eq_sum_norm_sq]

private lemma tendstoInMeasure_subset_row_sq_of_approxEquivInProb
    {Ω p : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype p] {N : ℕ → ℕ}
    {S : (n : ℕ) → Finset (Fin (N n))} {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (hXY : ApproxEquivInProb P X Y)
    (hratio : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (N n : ℝ) ≤ C * ((S n).card : ℝ)) :
    TendstoInMeasure P (fun n ω ↦ ((S n).card : ℝ)⁻¹ *
      ∑ i ∈ S n, ‖WithLp.toLp 2 (X n ω i) - WithLp.toLp 2 (Y n ω i)‖ ^ 2) atTop 0 := by
  obtain ⟨C, hC_pos, hC⟩ := hratio
  refine tendstoInMeasure_zero_of_eventually_nonneg_le
    ((approxEquivInProb_iff_sq P X Y).mp hXY) C hC_pos.le ?_
  filter_upwards [hC] with n hn ω
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ?_⟩
  rw [matrixFrobeniusSq_sub_eq_sum_norm_sq]
  have hle := subset_avg_le_ratio_mul (Finset.subset_univ (S n)) hC_pos
    (by simpa only [Finset.card_univ, Fintype.card_fin] using hn)
    (f := fun i ↦ ‖WithLp.toLp 2 (X n ω i) - WithLp.toLp 2 (Y n ω i)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _)
  simpa only [Finset.card_univ, Fintype.card_fin] using hle

/-- Row-wise empirical-average stability for pseudo-Lipschitz functions of order `k` under
`MeasureTheory.ApproxEquivInProb`. -/
theorem tendstoInMeasure_empiricalAvg_sub_of_approxEquivInProb
    {Ω p : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype p] {N : ℕ → ℕ}
    {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ} {φ : EuclideanSpace ℝ p → ℝ} {k : ℕ}
    (hφ : IsPseudoLipschitz k φ) (hXY : ApproxEquivInProb P X Y)
    (hX_bd : ∃ B > 0, Tendsto (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ *
      ∑ i : Fin (N n), ‖WithLp.toLp 2 (X n ω i)‖ ^ (2 * k)}) atTop (𝓝 0))
    (hY_bd : ∃ B > 0, Tendsto (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ *
      ∑ i : Fin (N n), ‖WithLp.toLp 2 (Y n ω i)‖ ^ (2 * k)}) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (WithLp.toLp 2 (X n ω i)) -
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (WithLp.toLp 2 (Y n ω i))) atTop 0 :=
  (tendstoInMeasure_abs_zero_iff' P).mp (tendstoInMeasure_empiricalAvg_sub_of_isPseudoLipschitz
    hφ (tendstoInMeasure_row_sq_of_approxEquivInProb hXY) hX_bd hY_bd)

/-- Finite-order row-wise empirical-average stability under `MeasureTheory.ApproxEquivInProb`. -/
theorem tendstoInMeasure_empiricalAvg_sub_of_approxEquivInProb_of_finiteOrder
    {Ω p : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype p] {N : ℕ → ℕ}
    {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ} {φ : EuclideanSpace ℝ p → ℝ}
    (hφ : IsPseudoLipschitzFiniteOrder φ) (hXY : ApproxEquivInProb P X Y)
    (hX_bd : IsUniformEmpMomentBounded P atTop (fun _ ↦ Finset.univ)
      (fun n i ω ↦ WithLp.toLp 2 (X n ω i)))
    (hY_bd : IsUniformEmpMomentBounded P atTop (fun _ ↦ Finset.univ)
      (fun n i ω ↦ WithLp.toLp 2 (Y n ω i))) :
    TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (WithLp.toLp 2 (X n ω i)) -
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (WithLp.toLp 2 (Y n ω i))) atTop 0 := by
  obtain ⟨k, hfk⟩ := (isPseudoLipschitzFiniteOrder_iff_exists φ).mp hφ
  exact tendstoInMeasure_empiricalAvg_sub_of_approxEquivInProb hfk hXY
    (hX_bd.tendsto_univ (2 * k)) (hY_bd.tendsto_univ (2 * k))

/-- Subset row-wise empirical-average stability under `MeasureTheory.ApproxEquivInProb` when
`(N n : ℝ) ≤ C * ((S n).card : ℝ)` eventually along `atTop`. -/
theorem tendstoInMeasure_empiricalAvg_subset_sub_of_approxEquivInProb
    {Ω p : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype p] {N : ℕ → ℕ}
    {S : (n : ℕ) → Finset (Fin (N n))} {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {φ : EuclideanSpace ℝ p → ℝ} {k : ℕ} (hφ : IsPseudoLipschitz k φ)
    (hXY : ApproxEquivInProb P X Y)
    (hratio : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (N n : ℝ) ≤ C * ((S n).card : ℝ))
    (hX_bd : ∃ B > 0, Tendsto (fun n ↦ P {ω | B ≤ ((S n).card : ℝ)⁻¹ *
      ∑ i ∈ S n, ‖WithLp.toLp 2 (X n ω i)‖ ^ (2 * k)}) atTop (𝓝 0))
    (hY_bd : ∃ B > 0, Tendsto (fun n ↦ P {ω | B ≤ ((S n).card : ℝ)⁻¹ *
      ∑ i ∈ S n, ‖WithLp.toLp 2 (Y n ω i)‖ ^ (2 * k)}) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (WithLp.toLp 2 (X n ω i)) -
        ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (WithLp.toLp 2 (Y n ω i))) atTop 0 :=
  tendstoInMeasure_empiricalAvg_subset_sub_of_isPseudoLipschitz hφ
    (tendstoInMeasure_subset_row_sq_of_approxEquivInProb hXY hratio) hX_bd hY_bd

/-- Paired discrete-matrix empirical-average stability under Hamming convergence for discrete
labels `A, B` and `MeasureTheory.ApproxEquivInProb` for matrices `U, V`. -/
theorem tendstoInMeasure_empiricalAvg_prod_sub_of_approxEquivInProb
    {Ω α p : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Finite α] [DecidableEq α] [Fintype p]
    {N : ℕ → ℕ} {A B : (n : ℕ) → Fin (N n) → Ω → α}
    {U V : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ} {φ : α × EuclideanSpace ℝ p → ℝ} {k : ℕ}
    (hφ : ∀ a : α, IsPseudoLipschitz k (fun x ↦ φ (a, x)))
    (hAB : TendstoInMeasure P (fun n ω ↦ (N n : ℝ)⁻¹ *
      ((Finset.univ.filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ)) atTop 0)
    (hUV : ApproxEquivInProb P U V)
    (hU_bd : ∃ M > 0, Tendsto (fun n ↦ P {ω | M ≤ (N n : ℝ)⁻¹ *
      ∑ i : Fin (N n), ‖WithLp.toLp 2 (U n ω i)‖ ^ (2 * (k + 1))}) atTop (𝓝 0))
    (hV_bd : ∃ M > 0, Tendsto (fun n ↦ P {ω | M ≤ (N n : ℝ)⁻¹ *
      ∑ i : Fin (N n), ‖WithLp.toLp 2 (V n ω i)‖ ^ (2 * (k + 1))}) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (A n i ω, WithLp.toLp 2 (U n ω i)) -
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (B n i ω, WithLp.toLp 2 (V n ω i))) atTop 0 :=
  (tendstoInMeasure_abs_zero_iff' P).mp (tendstoInMeasure_empiricalAvg_prod_sub_of_isPseudoLipschitz
    hφ hAB (tendstoInMeasure_row_sq_of_approxEquivInProb hUV) hU_bd hV_bd)

/-- Finite-order paired discrete-matrix empirical-average stability under Hamming convergence and
`MeasureTheory.ApproxEquivInProb`. -/
theorem tendstoInMeasure_empiricalAvg_prod_sub_of_approxEquivInProb_of_finiteOrder
    {Ω α p : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Finite α] [DecidableEq α] [Fintype p]
    {N : ℕ → ℕ} {A B : (n : ℕ) → Fin (N n) → Ω → α}
    {U V : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ} {φ : α × EuclideanSpace ℝ p → ℝ}
    (hφ : ∀ a : α, IsPseudoLipschitzFiniteOrder (fun x ↦ φ (a, x)))
    (hAB : TendstoInMeasure P (fun n ω ↦ (N n : ℝ)⁻¹ *
      ((Finset.univ.filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ)) atTop 0)
    (hUV : ApproxEquivInProb P U V)
    (hU_bd : IsUniformEmpMomentBounded P atTop (fun _ ↦ Finset.univ)
      (fun n i ω ↦ WithLp.toLp 2 (U n ω i)))
    (hV_bd : IsUniformEmpMomentBounded P atTop (fun _ ↦ Finset.univ)
      (fun n i ω ↦ WithLp.toLp 2 (V n ω i))) :
    TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (A n i ω, WithLp.toLp 2 (U n ω i)) -
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (B n i ω, WithLp.toLp 2 (V n ω i))) atTop 0 := by
  obtain ⟨k, L, hL, hb⟩ := IsPseudoLipschitzFiniteOrder.exists_uniform_bound_of_finite hφ
  have hφk : ∀ a : α, IsPseudoLipschitz k (fun x ↦ φ (a, x)) := fun a ↦
    (isPseudoLipschitz_iff k _).mpr ⟨L, hL, fun x y ↦ hb a x y⟩
  exact tendstoInMeasure_empiricalAvg_prod_sub_of_approxEquivInProb hφk hAB hUV
    (hU_bd.tendsto_univ (2 * (k + 1))) (hV_bd.tendsto_univ (2 * (k + 1)))

/-- Subset paired discrete-matrix empirical-average stability under Hamming convergence on `S n`,
`MeasureTheory.ApproxEquivInProb`, and bounded ratio `(N n : ℝ) ≤ C * ((S n).card : ℝ)`. -/
theorem tendstoInMeasure_empiricalAvg_subset_prod_sub_of_approxEquivInProb
    {Ω α p : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Finite α] [DecidableEq α] [Fintype p]
    {N : ℕ → ℕ} {S : (n : ℕ) → Finset (Fin (N n))} {A B : (n : ℕ) → Fin (N n) → Ω → α}
    {U V : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ} {φ : α × EuclideanSpace ℝ p → ℝ} {k : ℕ}
    (hφ : ∀ a : α, IsPseudoLipschitz k (fun x ↦ φ (a, x)))
    (hAB : TendstoInMeasure P (fun n ω ↦ ((S n).card : ℝ)⁻¹ *
      (((S n).filter fun i : Fin (N n) ↦ A n i ω ≠ B n i ω).card : ℝ)) atTop 0)
    (hUV : ApproxEquivInProb P U V)
    (hratio : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (N n : ℝ) ≤ C * ((S n).card : ℝ))
    (hU_bd : ∃ M > 0, Tendsto (fun n ↦ P {ω | M ≤ ((S n).card : ℝ)⁻¹ *
      ∑ i ∈ S n, ‖WithLp.toLp 2 (U n ω i)‖ ^ (2 * (k + 1))}) atTop (𝓝 0))
    (hV_bd : ∃ M > 0, Tendsto (fun n ↦ P {ω | M ≤ ((S n).card : ℝ)⁻¹ *
      ∑ i ∈ S n, ‖WithLp.toLp 2 (V n ω i)‖ ^ (2 * (k + 1))}) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (A n i ω, WithLp.toLp 2 (U n ω i)) -
        ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (B n i ω, WithLp.toLp 2 (V n ω i))) atTop 0 :=
  tendstoInMeasure_empiricalAvg_subset_prod_sub_of_isPseudoLipschitz hφ hAB
    (tendstoInMeasure_subset_row_sq_of_approxEquivInProb hUV hratio) hU_bd hV_bd

/-- Empirical-measure integral form of
`MeasureTheory.tendstoInMeasure_empiricalAvg_sub_of_approxEquivInProb`. -/
theorem tendstoInMeasure_integral_empiricalFiniteMeasure_sub_of_approxEquivInProb
    {Ω p : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype p] {N : ℕ → ℕ}
    {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ} {φ : EuclideanSpace ℝ p → ℝ} {k : ℕ}
    (hφ : IsPseudoLipschitz k φ) (hXY : ApproxEquivInProb P X Y)
    (hX_bd : ∃ B > 0, Tendsto (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ *
      ∑ i : Fin (N n), ‖WithLp.toLp 2 (X n ω i)‖ ^ (2 * k)}) atTop (𝓝 0))
    (hY_bd : ∃ B > 0, Tendsto (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ *
      ∑ i : Fin (N n), ‖WithLp.toLp 2 (Y n ω i)‖ ^ (2 * k)}) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦
        ∫ y, φ y ∂(TauCeti.Probability.empiricalFiniteMeasure
          (fun i ↦ WithLp.toLp 2 (X n ω i)) : Measure (EuclideanSpace ℝ p)) -
        ∫ y, φ y ∂(TauCeti.Probability.empiricalFiniteMeasure
          (fun i ↦ WithLp.toLp 2 (Y n ω i)) : Measure (EuclideanSpace ℝ p)))
      atTop 0 :=
  tendstoInMeasure_integral_empiricalFiniteMeasure_sub_of_isPseudoLipschitz
    hφ (tendstoInMeasure_row_sq_of_approxEquivInProb hXY) hX_bd hY_bd

end ApproxEquivBridges

/-! ### Subset Weak Law of Large Numbers and Uniform Empirical Moments for I.I.D. Arrays -/

section SubsetWLLN

private lemma isProbabilityMeasure_of_hasLaw_eventually
    {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace E] {μ : Measure E} {l : Filter ι} [l.NeBot] {N : ι → ℕ}
    {S : (n : ι) → Finset (Fin (N n))} {Z : (n : ι) → Fin (N n) → Ω → E}
    (hlaw : ∀ n, ∀ i ∈ S n, ProbabilityTheory.HasLaw (Z n i) μ P)
    (hcard : Tendsto (fun n ↦ ((S n).card : ℝ)) l atTop) :
    IsProbabilityMeasure μ := by
  have h_nonempty : ∀ᶠ n in l, (S n).Nonempty :=
    (hcard.eventually (eventually_ge_atTop 1)).mono fun n hn ↦
      Finset.card_pos.mp (by exact_mod_cast hn)
  obtain ⟨n₀, hn₀⟩ := h_nonempty.exists
  obtain ⟨i₀, hi₀⟩ := hn₀
  exact (hlaw n₀ i₀ hi₀).isProbabilityMeasure_iff.mp ‹_›

/-- **Subset empirical weak law of large numbers.** If `Z n i` are independent on `S n` with
common law `μ` under `P`, `MemLp φ 2 μ`, and `(S n).card → ∞` along `l`, then the empirical
averages `((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (Z n i ω)` converge in `P`-measure to `∫ x, φ x ∂μ`
along `l`. -/
theorem tendstoInMeasure_subset_avg_iIndepFun
    {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace E] {μ : Measure E} {l : Filter ι} {N : ι → ℕ}
    {S : (n : ι) → Finset (Fin (N n))} {Z : (n : ι) → Fin (N n) → Ω → E} {φ : E → ℝ}
    (hindep : ∀ n, ProbabilityTheory.iIndepFun (fun i : ↥(S n) ↦ Z n i.1) P)
    (hlaw : ∀ n, ∀ i ∈ S n, ProbabilityTheory.HasLaw (Z n i) μ P)
    (hcard : Tendsto (fun n ↦ ((S n).card : ℝ)) l atTop) (hφ : MemLp φ 2 μ) :
    TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (Z n i ω)) l (fun _ ↦ ∫ x, φ x ∂μ) := by
  by_cases hl : l = ⊥
  · subst hl; rw [tendstoInMeasure_iff_norm]; intro _ _; exact tendsto_bot
  have : l.NeBot := ⟨hl⟩
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw_eventually hlaw hcard
  have h_nonempty : ∀ᶠ n in l, (S n).Nonempty :=
    (hcard.eventually (eventually_ge_atTop 1)).mono fun n hn ↦
      Finset.card_pos.mp (by exact_mod_cast hn)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let A : ι → Ω → ℝ := fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (Z n i ω)
  have hmean : ∀ᶠ n in l, P[A n] = ∫ x, φ x ∂μ := by
    filter_upwards [h_nonempty] with n hn
    have hpos : ((S n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.card_ne_zero
    have hint : ∀ i ∈ S n, Integrable (fun ω ↦ φ (Z n i ω)) P := fun i hi ↦
      (hlaw n i hi).integrable_fun_comp (hφ.integrable one_le_two)
    have hterm : ∀ i ∈ S n, P[fun ω ↦ φ (Z n i ω)] = ∫ x, φ x ∂μ := fun i hi ↦ by
      simpa only [Function.comp_def] using (hlaw n i hi).integral_comp hφ.aestronglyMeasurable
    dsimp only [A]
    rw [integral_const_mul, integral_finsetSum (S n) hint, Finset.sum_congr rfl hterm,
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  have hvar : ∀ᶠ n in l, Var[A n; P] = ((S n).card : ℝ)⁻¹ * Var[φ; μ] := by
    filter_upwards [h_nonempty] with n hn
    have hmem : ∀ i ∈ S n, MemLp (fun ω ↦ φ (Z n i ω)) 2 P := fun i hi ↦
      (hlaw n i hi).memLp_fun_comp hφ
    have hcov_diag : ∀ i ∈ S n,
        cov[fun ω ↦ φ (Z n i ω), fun ω ↦ φ (Z n i ω); P] = Var[φ; μ] := fun i hi ↦ by
      have hcov_eq := (hlaw n i hi).covariance_fun_comp
        hφ.aestronglyMeasurable.aemeasurable hφ.aestronglyMeasurable.aemeasurable
      simpa only [ProbabilityTheory.covariance_self (hmem i hi).aestronglyMeasurable.aemeasurable,
        ProbabilityTheory.covariance_self hφ.aestronglyMeasurable.aemeasurable] using hcov_eq
    have hcov_off : ∀ i ∈ S n, ∀ j ∈ S n, i ≠ j →
        cov[fun ω ↦ φ (Z n i ω), fun ω ↦ φ (Z n j ω); P] = 0 := fun i hi j hj hij ↦ by
      have hindep_ij : Z n i ⟂ᵢ[P] Z n j :=
        (hindep n).indepFun (show (⟨i, hi⟩ : ↥(S n)) ≠ ⟨j, hj⟩ by simp [hij])
      have hindep_comp : (fun ω ↦ φ (Z n i ω)) ⟂ᵢ[P] (fun ω ↦ φ (Z n j ω)) := by
        simpa only [Function.comp_def] using
          hindep_ij.comp₀ (hlaw n i hi).aemeasurable (hlaw n j hj).aemeasurable
            ((hlaw n i hi).map_eq.symm ▸ hφ.aestronglyMeasurable.aemeasurable)
            ((hlaw n j hj).map_eq.symm ▸ hφ.aestronglyMeasurable.aemeasurable)
      exact hindep_comp.covariance_eq_zero (hmem i hi) (hmem j hj)
    have hsum_var : Var[fun ω ↦ ∑ i ∈ S n, φ (Z n i ω); P] = ((S n).card : ℝ) * Var[φ; μ] := by
      rw [ProbabilityTheory.variance_fun_sum' hmem]
      have hinner : ∀ i ∈ S n,
          (∑ j ∈ S n, cov[fun ω ↦ φ (Z n i ω), fun ω ↦ φ (Z n j ω); P]) = Var[φ; μ] :=
        fun i hi ↦ by
          rw [Finset.sum_eq_single i (fun j hj hji ↦ hcov_off i hi j hj hji.symm)
            (fun hni ↦ absurd hi hni)]
          exact hcov_diag i hi
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    dsimp only [A]
    rw [ProbabilityTheory.variance_const_mul, hsum_var]
    have hpos : ((S n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.card_ne_zero
    field_simp [hpos]
  have hmemA : ∀ n, MemLp (A n) 2 P := fun n ↦
    (memLp_finsetSum (S n) fun i hi ↦ (hlaw n i hi).memLp_fun_comp hφ).const_mul _
  have hlim_rhs : Tendsto (fun n ↦ ENNReal.ofReal (((S n).card : ℝ)⁻¹ * Var[φ; μ] / ε ^ 2))
      l (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa only [Function.comp_apply, zero_mul, zero_div] using
      ((tendsto_inv_atTop_zero.comp hcard).mul_const Var[φ; μ]).div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hmean, hvar] with n hn_mean hn_var
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (hmemA n) hε
  rw [hn_mean, hn_var] at hcheb
  simpa only [Real.norm_eq_abs, A] using hcheb

/-- Specialization of `MeasureTheory.tendstoInMeasure_subset_avg_iIndepFun` when independence holds
on the full index type `Fin (N n)`. -/
theorem tendstoInMeasure_subset_avg_iIndepFun_of_full
    {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace E] {μ : Measure E} {l : Filter ι} {N : ι → ℕ}
    {S : (n : ι) → Finset (Fin (N n))} {Z : (n : ι) → Fin (N n) → Ω → E} {φ : E → ℝ}
    (hindep : ∀ n, ProbabilityTheory.iIndepFun (Z n) P)
    (hlaw : ∀ n, ∀ i ∈ S n, ProbabilityTheory.HasLaw (Z n i) μ P)
    (hcard : Tendsto (fun n ↦ ((S n).card : ℝ)) l atTop) (hφ : MemLp φ 2 μ) :
    TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (Z n i ω)) l (fun _ ↦ ∫ x, φ x ∂μ) :=
  tendstoInMeasure_subset_avg_iIndepFun (fun n ↦ (hindep n).precomp Subtype.coe_injective)
    hlaw hcard hφ

/-- Full-index empirical weak law of large numbers for `iIndepFun` arrays with `N n → ∞`. -/
theorem tendstoInMeasure_avg_iIndepFun
    {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace E] {μ : Measure E} {l : Filter ι} {N : ι → ℕ}
    {Z : (n : ι) → Fin (N n) → Ω → E} {φ : E → ℝ}
    (hindep : ∀ n, ProbabilityTheory.iIndepFun (Z n) P)
    (hlaw : ∀ n i, ProbabilityTheory.HasLaw (Z n i) μ P)
    (hN : Tendsto (fun n ↦ (N n : ℝ)) l atTop) (hφ : MemLp φ 2 μ) :
    TendstoInMeasure P
      (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), φ (Z n i ω)) l (fun _ ↦ ∫ x, φ x ∂μ) := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    tendstoInMeasure_subset_avg_iIndepFun_of_full (S := fun _ ↦ Finset.univ)
      hindep (fun n i _ ↦ hlaw n i) (by simpa only [Finset.card_univ, Fintype.card_fin] using hN)
      hφ

/-- **Uniform empirical moment boundedness for i.i.d. subset arrays.** -/
theorem isUniformEmpMomentBounded_of_iIndepFun
    {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    {l : Filter ι} {N : ι → ℕ} {S : (n : ι) → Finset (Fin (N n))}
    {Z : (n : ι) → Fin (N n) → Ω → E}
    (hindep : ∀ n, ProbabilityTheory.iIndepFun (fun i : ↥(S n) ↦ Z n i.1) P)
    (hlaw : ∀ n, ∀ i ∈ S n, ProbabilityTheory.HasLaw (Z n i) μ P)
    (hcard : Tendsto (fun n ↦ ((S n).card : ℝ)) l atTop)
    (hmom : ∀ p : ℕ, Integrable (fun x : E ↦ ‖x‖ ^ p) μ) :
    IsUniformEmpMomentBounded P l S Z := by
  intro p
  set m : ℝ := ∫ x : E, ‖x‖ ^ p ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) p
  refine ⟨m + 1, by linarith, ?_⟩
  have hmeas : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ p) μ :=
    ((isPseudoLipschitz_norm.continuous.pow p).measurable).aestronglyMeasurable
  have hmem : MemLp (fun x : E ↦ ‖x‖ ^ p) 2 μ := by
    rw [memLp_two_iff_integrable_sq hmeas]
    simpa only [← pow_mul, mul_comm p 2] using hmom (2 * p)
  have hwlln := (tendstoInMeasure_iff_norm.mp
    (tendstoInMeasure_subset_avg_iIndepFun hindep hlaw hcard hmem)) 1 zero_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hwlln
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
  refine measure_mono fun ω (hω : m + 1 ≤ _) ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs]
  exact (show (1 : ℝ) ≤ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ‖Z n i ω‖ ^ p - m by linarith).trans
    (le_abs_self _)

/-- Full-array specialization of `MeasureTheory.isUniformEmpMomentBounded_of_iIndepFun`. -/
theorem isUniformEmpMomentBounded_of_iIndepFun_full
    {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    {l : Filter ι} {N : ι → ℕ} {S : (n : ι) → Finset (Fin (N n))}
    {Z : (n : ι) → Fin (N n) → Ω → E}
    (hindep : ∀ n, ProbabilityTheory.iIndepFun (Z n) P)
    (hlaw : ∀ n, ∀ i ∈ S n, ProbabilityTheory.HasLaw (Z n i) μ P)
    (hcard : Tendsto (fun n ↦ ((S n).card : ℝ)) l atTop)
    (hmom : ∀ p : ℕ, Integrable (fun x : E ↦ ‖x‖ ^ p) μ) :
    IsUniformEmpMomentBounded P l S Z :=
  isUniformEmpMomentBounded_of_iIndepFun
    (fun n ↦ (hindep n).precomp Subtype.coe_injective) hlaw hcard hmom

/-- Every order-`k` pseudo-Lipschitz map `φ : E → ℝ` belongs to `L²(μ)` on any finite measure `μ`
having finite `2(k + 1)`-th norm moment. -/
theorem IsPseudoLipschitz.memLp_two {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {φ : E → ℝ} {k : ℕ}
    (hφ : IsPseudoLipschitz k φ) (hmom : Integrable (fun x : E ↦ ‖x‖ ^ (2 * (k + 1))) μ) :
    MemLp φ 2 μ := by
  obtain ⟨C, _, hb⟩ := hφ.exists_norm_le_one_add_pow
  have hmeas : AEStronglyMeasurable φ μ := hφ.measurable.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (((integrable_const (1 : ℝ)).add hmom).const_mul (4 * C ^ 2)).mono'
    (hmeas.pow 2) (Eventually.of_forall fun x ↦ ?_)
  have h1 : |φ x| ≤ C * (1 + ‖x‖ ^ (k + 1)) := by simpa only [Real.norm_eq_abs] using hb x
  have h3 : (1 + ‖x‖ ^ (k + 1)) ^ 2 ≤ 4 * (1 + ‖x‖ ^ (2 * (k + 1))) := by
    have hpow := add_pow_le_two_pow_mul_add_pow (zero_le_one' ℝ)
      (pow_nonneg (norm_nonneg x) (k + 1)) 2
    simpa only [one_pow, ← pow_mul, mul_comm (k + 1) 2, show (2 : ℝ) ^ 2 = 4 by norm_num] using hpow
  calc ‖φ x ^ 2‖ = |φ x| ^ 2 := by rw [Real.norm_eq_abs, abs_pow]
    _ ≤ C ^ 2 * (1 + ‖x‖ ^ (k + 1)) ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ C ^ 2 * (4 * (1 + ‖x‖ ^ (2 * (k + 1)))) := mul_le_mul_of_nonneg_left h3 (sq_nonneg C)
    _ = 4 * C ^ 2 * (1 + ‖x‖ ^ (2 * (k + 1))) := by ring

/-- Every finite-order pseudo-Lipschitz map `φ : E → ℝ` belongs to `L²(μ)` on any finite measure
`μ` having finite norm moments of all orders. -/
theorem IsPseudoLipschitzFiniteOrder.memLp_two {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {φ : E → ℝ} (hφ : IsPseudoLipschitzFiniteOrder φ)
    (hmom : ∀ p : ℕ, Integrable (fun x : E ↦ ‖x‖ ^ p) μ) : MemLp φ 2 μ := by
  obtain ⟨k, hfk⟩ := (isPseudoLipschitzFiniteOrder_iff_exists φ).mp hφ
  exact hfk.memLp_two (hmom (2 * (k + 1)))

/-- Subset empirical weak law of large numbers for an order-`k` pseudo-Lipschitz test function
`φ : E → ℝ` and an `iIndepFun` array with finite `2(k + 1)`-th norm moment. -/
theorem tendstoInMeasure_subset_avg_iIndepFun_of_isPseudoLipschitz
    {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    {l : Filter ι} {N : ι → ℕ} {S : (n : ι) → Finset (Fin (N n))}
    {Z : (n : ι) → Fin (N n) → Ω → E} {φ : E → ℝ} {k : ℕ} (hφ : IsPseudoLipschitz k φ)
    (hindep : ∀ n, ProbabilityTheory.iIndepFun (fun i : ↥(S n) ↦ Z n i.1) P)
    (hlaw : ∀ n, ∀ i ∈ S n, ProbabilityTheory.HasLaw (Z n i) μ P)
    (hcard : Tendsto (fun n ↦ ((S n).card : ℝ)) l atTop)
    (hmom : Integrable (fun x : E ↦ ‖x‖ ^ (2 * (k + 1))) μ) :
    TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (Z n i ω)) l (fun _ ↦ ∫ x, φ x ∂μ) := by
  by_cases hl : l = ⊥
  · subst hl; rw [tendstoInMeasure_iff_norm]; intro _ _; exact tendsto_bot
  have : l.NeBot := ⟨hl⟩
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw_eventually hlaw hcard
  exact tendstoInMeasure_subset_avg_iIndepFun hindep hlaw hcard (hφ.memLp_two hmom)

/-- Subset empirical weak law of large numbers for a finite-order pseudo-Lipschitz test function
`φ : E → ℝ` and an `iIndepFun` array with finite norm moments of all orders. -/
theorem tendstoInMeasure_subset_avg_iIndepFun_of_isPseudoLipschitzFiniteOrder
    {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    {l : Filter ι} {N : ι → ℕ} {S : (n : ι) → Finset (Fin (N n))}
    {Z : (n : ι) → Fin (N n) → Ω → E} {φ : E → ℝ} (hφ : IsPseudoLipschitzFiniteOrder φ)
    (hindep : ∀ n, ProbabilityTheory.iIndepFun (fun i : ↥(S n) ↦ Z n i.1) P)
    (hlaw : ∀ n, ∀ i ∈ S n, ProbabilityTheory.HasLaw (Z n i) μ P)
    (hcard : Tendsto (fun n ↦ ((S n).card : ℝ)) l atTop)
    (hmom : ∀ p : ℕ, Integrable (fun x : E ↦ ‖x‖ ^ p) μ) :
    TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (Z n i ω)) l (fun _ ↦ ∫ x, φ x ∂μ) := by
  obtain ⟨k, hfk⟩ := (isPseudoLipschitzFiniteOrder_iff_exists φ).mp hφ
  exact tendstoInMeasure_subset_avg_iIndepFun_of_isPseudoLipschitz hfk hindep hlaw hcard
    (hmom (2 * (k + 1)))

/-- Subset empirical weak law of large numbers on discrete-normed product spaces `α × E` when
each slice `x ↦ φ (a, x)` is pseudo-Lipschitz of order `k` and the `2(k + 1)`-th moment of the
second coordinate is finite under `μ`. -/
theorem tendstoInMeasure_subset_avg_iIndepFun_prod_of_isPseudoLipschitz
    {Ω α E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure (α × E)} {l : Filter ι} {N : ι → ℕ} {S : (n : ι) → Finset (Fin (N n))}
    {A : (n : ι) → Fin (N n) → Ω → α} {U : (n : ι) → Fin (N n) → Ω → E}
    {φ : α × E → ℝ} {k : ℕ} (hφ : ∀ a : α, IsPseudoLipschitz k (fun x ↦ φ (a, x)))
    (hindep : ∀ n,
      ProbabilityTheory.iIndepFun (fun i : ↥(S n) ↦ fun ω ↦ (A n i.1 ω, U n i.1 ω)) P)
    (hlaw : ∀ n, ∀ i ∈ S n, ProbabilityTheory.HasLaw (fun ω ↦ (A n i ω, U n i ω)) μ P)
    (hcard : Tendsto (fun n ↦ ((S n).card : ℝ)) l atTop)
    (hmom : Integrable (fun p : α × E ↦ ‖p.2‖ ^ (2 * (k + 1))) μ) :
    TendstoInMeasure P
      (fun n ω ↦ ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, φ (A n i ω, U n i ω))
      l (fun _ ↦ ∫ p, φ p ∂μ) := by
  classical
  by_cases hl : l = ⊥
  · subst hl; rw [tendstoInMeasure_iff_norm]; intro _ _; exact tendsto_bot
  have : l.NeBot := ⟨hl⟩
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw_eventually hlaw hcard
  have : Fintype α := Fintype.ofFinite α
  choose Ca hCa_nn hCa_bd using fun a : α ↦ (hφ a).exists_norm_le_one_add_pow
  set C : ℝ := ∑ a : α, Ca a
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun a _ ↦ hCa_nn a
  have hmeas : Measurable φ := by
    have hdecomp : φ = fun p : α × E ↦ ∑ a : α, if p.1 = a then φ (a, p.2) else 0 := by
      ext ⟨a, x⟩; simp
    rw [hdecomp]
    exact Finset.measurable_sum Finset.univ fun a _ ↦ Measurable.ite
      (measurable_fst (measurableSet_singleton a)) ((hφ a).measurable.comp measurable_snd)
      measurable_const
  have hmem : MemLp φ 2 μ := by
    rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
    refine (((integrable_const (1 : ℝ)).add hmom).const_mul (4 * C ^ 2)).mono'
      (hmeas.aestronglyMeasurable.pow 2) (Eventually.of_forall fun ⟨a, x⟩ ↦ ?_)
    have ha : Ca a ≤ C := Finset.single_le_sum (fun b _ ↦ hCa_nn b) (Finset.mem_univ a)
    have hca : |φ (a, x)| ≤ Ca a * (1 + ‖x‖ ^ (k + 1)) := by
      simpa only [Real.norm_eq_abs] using hCa_bd a x
    have hpt : |φ (a, x)| ≤ C * (1 + ‖x‖ ^ (k + 1)) :=
      hca.trans (mul_le_mul_of_nonneg_right ha (by positivity))
    have hsq2 : (1 + ‖x‖ ^ (k + 1)) ^ 2 ≤ 4 * (1 + ‖x‖ ^ (2 * (k + 1))) := by
      have hpow := add_pow_le_two_pow_mul_add_pow (zero_le_one' ℝ)
        (pow_nonneg (norm_nonneg x) (k + 1)) 2
      simpa only [one_pow, ← pow_mul, mul_comm (k + 1) 2, show (2 : ℝ) ^ 2 = 4 by norm_num] using
        hpow
    calc ‖φ (a, x) ^ 2‖ = |φ (a, x)| ^ 2 := by rw [Real.norm_eq_abs, abs_pow]
      _ ≤ C ^ 2 * (1 + ‖x‖ ^ (k + 1)) ^ 2 := by
          simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hpt 2
      _ ≤ C ^ 2 * (4 * (1 + ‖x‖ ^ (2 * (k + 1)))) := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg C)
      _ = 4 * C ^ 2 * (1 + ‖x‖ ^ (2 * (k + 1))) := by ring
  exact tendstoInMeasure_subset_avg_iIndepFun hindep hlaw hcard hmem

end SubsetWLLN

/-! ### Sharpness Counterexample Without Empirical Moment Bounds -/

section Counterexamples

private lemma not_exists_sq_bound_of_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin 1) ℝ)
    (hge : ∀ (n : ℕ) (ω : Ω),
      (n + 1 : ℝ) ^ 2 ≤ ∑ i : Fin (n + 1), ‖WithLp.toLp 2 (Z n ω i)‖ ^ 2) :
    ¬ (∃ B > 0, Tendsto (fun n ↦ P {ω | B ≤ ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (n + 1), ‖WithLp.toLp 2 (Z n ω i)‖ ^ 2}) atTop (𝓝 0)) := by
  rintro ⟨B, _, hB⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((ENNReal.tendsto_nhds_zero.mp hB) (1 / 2) (by norm_num))
  obtain ⟨m, hm⟩ := exists_nat_gt B
  let n : ℕ := max K m
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hle : ∀ ω, B ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖WithLp.toLp 2 (Z n ω i)‖ ^ 2 :=
    fun ω ↦ by
      have hm_le : B < (n + 1 : ℝ) := by
        have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right K m
        linarith
      have hinv : (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ * (n + 1 : ℝ) ^ 2 := by
        push_cast; rw [sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      calc B ≤ (n + 1 : ℝ) := hm_le.le
        _ = ((n + 1 : ℕ) : ℝ)⁻¹ * (n + 1 : ℝ) ^ 2 := hinv
        _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖WithLp.toLp 2 (Z n ω i)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hge n ω) (by positivity)
  have hset :
      {ω : Ω | B ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖WithLp.toLp 2 (Z n ω i)‖ ^ 2} =
        Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, hle ω, Set.mem_univ]
  have hmeas := hK n (le_max_left K m)
  rw [hset, measure_univ] at hmeas
  exact absurd hmeas (by norm_num)

/-- **Sharpness counterexample without empirical moment bounds:** on every probability space
`(Ω, P)`, there exist sequences `X, Y : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin 1) ℝ` satisfying
`MeasureTheory.ApproxEquivInProb P X Y`, yet both `X` and `Y` fail empirical second-moment
boundedness in probability and the difference of their empirical quadratic averages fails to
converge to `0` in `P`-measure. -/
theorem exists_not_tendstoInMeasure_empiricalAvg_sq_without_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ (N : ℕ → ℕ) (X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin 1) ℝ),
      ApproxEquivInProb P X Y ∧
        ¬ (∃ B > 0, Tendsto (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ *
          ∑ i : Fin (N n), ‖WithLp.toLp 2 (X n ω i)‖ ^ 2}) atTop (𝓝 0)) ∧
        ¬ (∃ B > 0, Tendsto (fun n ↦ P {ω | B ≤ (N n : ℝ)⁻¹ *
          ∑ i : Fin (N n), ‖WithLp.toLp 2 (Y n ω i)‖ ^ 2}) atTop (𝓝 0)) ∧
        ¬ TendstoInMeasure P
          (fun n ω ↦ (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖WithLp.toLp 2 (X n ω i)‖ ^ 2 -
            (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖WithLp.toLp 2 (Y n ω i)‖ ^ 2) atTop 0 := by
  let N : ℕ → ℕ := fun n ↦ n + 1
  let X : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin 1) ℝ :=
    fun n _ ↦ Matrix.of fun i _ ↦ if i = 0 then (n + 2 : ℝ) else 0
  let Y : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin 1) ℝ :=
    fun n _ ↦ Matrix.of fun i _ ↦ if i = 0 then (n + 1 : ℝ) else 0
  have hrowX : ∀ n ω, ∑ i : Fin (N n), ‖WithLp.toLp 2 (X n ω i)‖ ^ 2 = ((n + 2 : ℝ)) ^ 2 := by
    intro n ω
    have hpt : ∀ i : Fin (N n),
        ‖WithLp.toLp 2 (X n ω i)‖ ^ 2 = if i = 0 then ((n + 2 : ℝ)) ^ 2 else 0 := fun i ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs, X, Matrix.of_apply]
      split_ifs <;> norm_num
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hrowY : ∀ n ω, ∑ i : Fin (N n), ‖WithLp.toLp 2 (Y n ω i)‖ ^ 2 = ((n + 1 : ℝ)) ^ 2 := by
    intro n ω
    have hpt : ∀ i : Fin (N n),
        ‖WithLp.toLp 2 (Y n ω i)‖ ^ 2 = if i = 0 then ((n + 1 : ℝ)) ^ 2 else 0 := fun i ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs, Y, Matrix.of_apply]
      split_ifs <;> norm_num
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨N, X, Y, ?_, ?_, ?_, ?_⟩
  · rw [approxEquivInProb_iff_sq, tendstoInMeasure_iff_norm]
    intro ε hε
    have hfrob : ∀ n ω, matrixFrobeniusSq (X n ω - Y n ω) = 1 := fun n ω ↦ by
      rw [matrixFrobeniusSq_def]
      have hpt : ∀ i : Fin (N n),
          (∑ j : Fin 1, (X n ω - Y n ω) i j ^ 2) = if i = 0 then (1 : ℝ) else 0 := fun i ↦ by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.sub_apply,
          X, Y, Matrix.of_apply]
        split_ifs <;> norm_num
      simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine tendsto_const_nhds.congr' (EventuallyEq.symm (eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩))
    have hlt : (N n : ℝ)⁻¹ < ε := by
      have h1 : (N n : ℝ)⁻¹ ≤ ((K : ℝ) + 1)⁻¹ := by dsimp only [N]; push_cast; gcongr
      exact h1.trans_lt (by simpa only [one_div] using hK)
    have hempty :
        {ω : Ω | ε ≤ ‖(N n : ℝ)⁻¹ * matrixFrobeniusSq (X n ω - Y n ω) - (0 : Ω → ℝ) ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, hfrob n ω, mul_one,
        Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), Set.mem_empty_iff_false,
        iff_false, not_le, hlt]
    dsimp only
    rw [hempty, measure_empty]
  · refine not_exists_sq_bound_of_ge P X fun n ω ↦ ?_
    rw [hrowX n ω]; gcongr; linarith
  · refine not_exists_sq_bound_of_ge P Y fun n ω ↦ ?_
    rw [hrowY n ω]
  · intro hlim
    have h1 := (tendstoInMeasure_iff_norm.mp hlim) 1 zero_lt_one
    have hset : ∀ n : ℕ,
        {ω : Ω | 1 ≤ ‖(N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖WithLp.toLp 2 (X n ω i)‖ ^ 2 -
          (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖WithLp.toLp 2 (Y n ω i)‖ ^ 2 -
          (0 : Ω → ℝ) ω‖} = Set.univ := fun n ↦ by
      ext ω
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, hrowX n ω, hrowY n ω,
        Set.mem_univ, iff_true]
      have hN_pos : (0 : ℝ) < (N n : ℝ) := by dsimp only [N]; positivity
      have hN_eq : (N n : ℝ) = n + 1 := by dsimp only [N]; push_cast; rfl
      have hdiff : (N n : ℝ)⁻¹ * (n + 2 : ℝ) ^ 2 - (N n : ℝ)⁻¹ * (n + 1 : ℝ) ^ 2 =
          2 + (n + 1 : ℝ)⁻¹ := by
        rw [hN_eq]; field_simp [hN_pos.ne']; ring
      rw [hdiff, Real.norm_of_nonneg (by positivity)]
      linarith [show (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ by positivity]
    simp_rw [hset, measure_univ] at h1
    exact one_ne_zero (tendsto_const_nhds_iff.mp h1)

end Counterexamples

end MeasureTheory

end
