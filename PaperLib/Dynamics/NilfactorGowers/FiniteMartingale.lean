module

public import PaperLib.Dynamics.NilfactorGowers.VariationOscillation

import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count

/-!
# Finite-Space Partition Martingale Oscillation and $\lambda$-Jump Inequalities

Elementary finite-space martingale theory used to prove anisotropic dyadic martingale oscillation
and $\lambda$-jump bounds on $\mathbb{R}^d$:

- Partition conditional expectations (`finCondAvg`), tower property (`finCondAvg_finCondAvg`),
  and weighted $L^2$ orthogonality (`sum_weighted_norm_sub_sq`,
  `sum_weighted_stopped_norm_sub_sq`).
- Doob's $L^p$ maximal inequality (`finite_doob_maximal_rpow_le`, $1 < p < \infty$) on finite
  filtrations.
- The Garsia–Neveu lemma (`garsia_neveu_finite`, $q > 1$) and its application to greedy
  stopping-time $\lambda$-jump bounds (`finite_martingale_jump_rpow_le`) and forward-filtration
  oscillation bounds for $2 \le p < \infty$.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace MeasureTheory.ContinuousPolyVar

@[expose] public section

/-- A finite-space partition represented by the block containing each point. -/
def IsFinPartition {Ω : Type*} (P : Ω → Finset Ω) : Prop :=
  (∀ ω, ω ∈ P ω) ∧ ∀ ω ω', ω' ∈ P ω → P ω' = P ω

theorem isFinPartition_def {Ω : Type*} (P : Ω → Finset Ω) :
    IsFinPartition P ↔ (∀ ω, ω ∈ P ω) ∧ ∀ ω ω', ω' ∈ P ω → P ω' = P ω := Iff.rfl

/-- Constancy of a function on each block of a finite partition. -/
def IsFinConstOn {Ω α : Type*} (P : Ω → Finset Ω) (g : Ω → α) : Prop :=
  ∀ ω ω', ω' ∈ P ω → g ω' = g ω

theorem isFinConstOn_def {Ω α : Type*} (P : Ω → Finset Ω) (g : Ω → α) :
    IsFinConstOn P g ↔ ∀ ω ω', ω' ∈ P ω → g ω' = g ω := Iff.rfl

/-- Conditional average of a complex-valued function over the blocks of a finite partition. -/
noncomputable def finCondAvg {Ω : Type*} (P : Ω → Finset Ω) (f : Ω → ℂ) (ω : Ω) : ℂ :=
  (((P ω).card : ℝ)⁻¹ : ℂ) * ∑ ω' ∈ P ω, f ω'

theorem finCondAvg_def {Ω : Type*} (P : Ω → Finset Ω) (f : Ω → ℂ) (ω : Ω) :
    finCondAvg P f ω = (((P ω).card : ℝ)⁻¹ : ℂ) * ∑ ω' ∈ P ω, f ω' := rfl

@[simp]
theorem finCondAvg_zero {Ω : Type*} (P : Ω → Finset Ω) (ω : Ω) :
    finCondAvg P 0 ω = 0 := by
  simp [finCondAvg]

end

section FinitePartitionBasics

private lemma IsFinPartition.mem_symm {Ω : Type*} {P : Ω → Finset Ω} (hP : IsFinPartition P)
    {ω ω' : Ω} (h : ω' ∈ P ω) : ω ∈ P ω' := by
  rw [hP.2 ω ω' h]
  exact hP.1 ω

private lemma IsFinPartition.card_pos {Ω : Type*} {P : Ω → Finset Ω} (hP : IsFinPartition P)
    (ω : Ω) : 0 < (P ω).card :=
  Finset.card_pos.mpr ⟨ω, hP.1 ω⟩

private lemma isFinConstOn_finCondAvg {Ω : Type*} {P : Ω → Finset Ω} (hP : IsFinPartition P)
    (f : Ω → ℂ) : IsFinConstOn P (finCondAvg P f) := fun ω ω' h => by
  simp only [finCondAvg, hP.2 ω ω' h]

private lemma isFinConstOn_of_subset {Ω α : Type*} {P₁ P₂ : Ω → Finset Ω}
    (hsub : ∀ ω, P₂ ω ⊆ P₁ ω) {g : Ω → α} (hg : IsFinConstOn P₁ g) : IsFinConstOn P₂ g :=
  fun ω ω' h => hg ω ω' (hsub ω h)

private lemma ite_mem_finPartition_eq {Ω α : Type*} [Zero α] {P : Ω → Finset Ω}
    (hP : IsFinPartition P) {v : Ω → α} (hv : IsFinConstOn P v) (ω ω' : Ω)
    [Decidable (ω' ∈ P ω)] [Decidable (ω ∈ P ω')] :
    (if ω' ∈ P ω then v ω else 0) = (if ω ∈ P ω' then v ω' else 0) := by
  by_cases hmem : ω' ∈ P ω
  · have hmem' : ω ∈ P ω' := hP.mem_symm hmem
    simp only [hmem, hmem', ↓reduceIte]
    exact (hv ω ω' hmem).symm
  · have hmem' : ω ∉ P ω' := fun h => hmem (hP.mem_symm h)
    simp only [hmem, hmem', ↓reduceIte]

private lemma sum_mul_finCondAvg {Ω : Type*} [Fintype Ω] {P : Ω → Finset Ω}
    (hP : IsFinPartition P) {g : Ω → ℂ} (hg : IsFinConstOn P g) (f : Ω → ℂ) :
    ∑ ω : Ω, g ω * finCondAvg P f ω = ∑ ω : Ω, g ω * f ω := by
  classical
  have h1 : ∀ ω : Ω, g ω * finCondAvg P f ω =
      ∑ ω' : Ω, if ω' ∈ P ω then g ω * (((P ω).card : ℝ)⁻¹ : ℂ) * f ω' else 0 := fun ω => by
    rw [finCondAvg, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  have h2 : ∀ ω : Ω,
      (if ω' ∈ P ω then g ω * (((P ω).card : ℝ)⁻¹ : ℂ) * f ω' else 0) =
      (if ω ∈ P ω' then g ω' * (((P ω').card : ℝ)⁻¹ : ℂ) * f ω' else 0) := fun ω =>
    ite_mem_finPartition_eq hP (v := fun x => g x * (((P x).card : ℝ)⁻¹ : ℂ) * f ω')
      (fun x y h => by dsimp only; rw [hg x y h, hP.2 x y h]) ω ω'
  simp_rw [h2, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hneR : ((P ω').card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP.card_pos ω').ne'
  calc ((P ω').card : ℂ) * (g ω' * (((P ω').card : ℝ)⁻¹ : ℂ) * f ω')
      = (((((P ω').card : ℝ) * ((P ω').card : ℝ)⁻¹ : ℝ) : ℂ)) * (g ω' * f ω') := by
        push_cast; ring
    _ = g ω' * f ω' := by rw [mul_inv_cancel₀ hneR, Complex.ofReal_one, one_mul]

private lemma sum_mul_norm_finCondAvg_le {Ω : Type*} [Fintype Ω] {P : Ω → Finset Ω}
    (hP : IsFinPartition P) {g : Ω → ℝ} (hg0 : ∀ ω, 0 ≤ g ω) (hg : IsFinConstOn P g)
    (f : Ω → ℂ) :
    ∑ ω : Ω, g ω * ‖finCondAvg P f ω‖ ≤ ∑ ω : Ω, g ω * ‖f ω‖ := by
  classical
  have hstep : ∀ ω : Ω, g ω * ‖finCondAvg P f ω‖ ≤
      ∑ ω' : Ω, if ω' ∈ P ω then g ω * ((P ω).card : ℝ)⁻¹ * ‖f ω'‖ else 0 := fun ω => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    calc g ω * ‖finCondAvg P f ω‖
        = g ω * (‖(((P ω).card : ℝ)⁻¹ : ℂ)‖ * ‖∑ ω' ∈ P ω, f ω'‖) := by
          rw [finCondAvg, norm_mul]
      _ ≤ g ω * (((P ω).card : ℝ)⁻¹ * ∑ ω' ∈ P ω, ‖f ω'‖) := by
          gcongr
          · exact hg0 ω
          · rw [norm_inv, Complex.norm_real, Real.norm_natCast]
          · exact norm_sum_le _ _
      _ = ∑ ω' ∈ P ω, g ω * ((P ω).card : ℝ)⁻¹ * ‖f ω'‖ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω' _ => by ring
  refine (Finset.sum_le_sum fun ω _ => hstep ω).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  have h2 : ∀ ω : Ω,
      (if ω' ∈ P ω then g ω * ((P ω).card : ℝ)⁻¹ * ‖f ω'‖ else 0) =
      (if ω ∈ P ω' then g ω' * ((P ω').card : ℝ)⁻¹ * ‖f ω'‖ else 0) := fun ω =>
    ite_mem_finPartition_eq hP (v := fun x => g x * ((P x).card : ℝ)⁻¹ * ‖f ω'‖)
      (fun x y h => by dsimp only; rw [hg x y h, hP.2 x y h]) ω ω'
  simp_rw [h2, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hne : ((P ω').card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP.card_pos ω').ne'
  field_simp [hne]

/-- Tower property for finite-partition conditional averages. -/
public theorem finCondAvg_finCondAvg {Ω : Type*} {P₁ P₂ : Ω → Finset Ω}
    (hP₁ : IsFinPartition P₁) (hP₂ : IsFinPartition P₂) (hsub : ∀ ω, P₂ ω ⊆ P₁ ω) (f : Ω → ℂ) :
    finCondAvg P₁ (finCondAvg P₂ f) = finCondAvg P₁ f := by
  classical
  ext ω₀
  simp only [finCondAvg]
  congr 1
  have hP2_sub : ∀ ω ∈ P₁ ω₀, P₂ ω ⊆ P₁ ω₀ := fun ω hω =>
    (hsub ω).trans (hP₁.2 ω₀ ω hω).subset
  have h1 : ∀ ω ∈ P₁ ω₀, (((P₂ ω).card : ℝ)⁻¹ : ℂ) * ∑ ω' ∈ P₂ ω, f ω' =
      ∑ ω' ∈ P₁ ω₀, if ω' ∈ P₂ ω then (((P₂ ω).card : ℝ)⁻¹ : ℂ) * f ω' else 0 := fun ω hω => by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hP2_sub ω hω), Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' hω' => ?_
  have h2 : ∀ ω ∈ P₁ ω₀,
      (if ω' ∈ P₂ ω then (((P₂ ω).card : ℝ)⁻¹ : ℂ) * f ω' else 0) =
      (if ω ∈ P₂ ω' then (((P₂ ω').card : ℝ)⁻¹ : ℂ) * f ω' else 0) := fun ω _ =>
    ite_mem_finPartition_eq hP₂ (v := fun x => (((P₂ x).card : ℝ)⁻¹ : ℂ) * f ω')
      (fun x y h => by dsimp only; rw [hP₂.2 x y h]) ω ω'
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hP2_sub ω' hω'),
    Finset.sum_const, nsmul_eq_mul]
  have hneR : ((P₂ ω').card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP₂.card_pos ω').ne'
  calc ((P₂ ω').card : ℂ) * ((((P₂ ω').card : ℝ)⁻¹ : ℂ) * f ω')
      = ((((P₂ ω').card : ℝ) * ((P₂ ω').card : ℝ)⁻¹ : ℝ) : ℂ) * f ω' := by push_cast; ring
    _ = f ω' := by rw [mul_inv_cancel₀ hneR, Complex.ofReal_one, one_mul]

private lemma finCondAvg_eq_self_of_isFinConstOn {Ω : Type*} {P : Ω → Finset Ω}
    (hP : IsFinPartition P) {f : Ω → ℂ} (hf : IsFinConstOn P f) : finCondAvg P f = f := by
  ext ω
  simp only [finCondAvg]
  have hsum : ∑ ω' ∈ P ω, f ω' = ∑ _ω' ∈ P ω, f ω :=
    Finset.sum_congr rfl fun ω' hω' => hf ω ω' hω'
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hneR : ((P ω).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP.card_pos ω).ne'
  calc (((P ω).card : ℝ)⁻¹ : ℂ) * (((P ω).card : ℂ) * f ω)
      = ((((P ω).card : ℝ)⁻¹ * ((P ω).card : ℝ) : ℝ) : ℂ) * f ω := by push_cast; ring
    _ = f ω := by rw [inv_mul_cancel₀ hneR, Complex.ofReal_one, one_mul]

private lemma filtration_subset_of_le {Ω : Type*} {P : ℕ → Ω → Finset Ω}
    (href : ∀ n ω, P (n + 1) ω ⊆ P n ω) {n m : ℕ} (hnm : n ≤ m) (ω : Ω) :
    P m ω ⊆ P n ω := by
  induction hnm with
  | refl => exact Subset.rfl
  | step _ ih => exact (href _ ω).trans ih

private lemma norm_sub_sq_eq (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (starRingEnd ℂ b * a).re := by
  have h1 : ‖a - b‖ ^ 2 = (starRingEnd ℂ (a - b) * (a - b)).re := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1, map_sub, sub_mul, mul_sub, mul_sub]
  simp only [Complex.sub_re, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsym : (starRingEnd ℂ a * b).re = (starRingEnd ℂ b * a).re := by
    rw [← Complex.conj_re (starRingEnd ℂ a * b), map_mul]
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  linarith

private lemma norm_add_sq_eq (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (starRingEnd ℂ a * b).re := by
  have h := norm_sub_sq_eq b (-a)
  simp only [sub_neg_eq_add, norm_neg, map_neg, neg_mul, Complex.neg_re] at h
  rw [add_comm] at h
  linarith

/-- Weighted $L^2$ orthogonality for finite-partition conditional averages. -/
public theorem sum_weighted_norm_sub_sq {Ω : Type*} [Fintype Ω] {P : ℕ → Ω → Finset Ω}
    (hP : ∀ n, IsFinPartition (P n)) (href : ∀ n ω, P (n + 1) ω ⊆ P n ω)
    (f : Ω → ℂ) {n m : ℕ} (hnm : n ≤ m) {w : Ω → ℝ} (hw : IsFinConstOn (P n) w) :
    ∑ ω : Ω, w ω * ‖finCondAvg (P m) f ω - finCondAvg (P n) f ω‖ ^ 2 =
      ∑ ω : Ω, w ω * (‖finCondAvg (P m) f ω‖ ^ 2 - ‖finCondAvg (P n) f ω‖ ^ 2) := by
  set Fm := finCondAvg (P m) f with hFm_def
  set Fn := finCondAvg (P n) f with hFn_def
  have hFn : finCondAvg (P n) Fm = Fn :=
    finCondAvg_finCondAvg (hP n) (hP m) (filtration_subset_of_le href hnm) f
  have hg : IsFinConstOn (P n) (fun ω => (w ω : ℂ) * starRingEnd ℂ (Fn ω)) := fun ω ω' h => by
    dsimp only; rw [hw ω ω' h, hFn_def, isFinConstOn_finCondAvg (hP n) f ω ω' h]
  have hcross : ∑ ω : Ω, ((w ω : ℂ) * starRingEnd ℂ (Fn ω)) * Fm ω =
      ∑ ω : Ω, ((w ω : ℂ) * starRingEnd ℂ (Fn ω)) * Fn ω := by
    rw [← sum_mul_finCondAvg (hP n) hg Fm, hFn]
  have hre := congrArg Complex.re hcross
  simp only [Complex.re_sum] at hre
  have hre_lhs : ∀ ω : Ω,
      (((w ω : ℂ) * starRingEnd ℂ (Fn ω)) * Fm ω).re =
        w ω * (starRingEnd ℂ (Fn ω) * Fm ω).re := fun ω => by
    rw [mul_assoc, Complex.re_ofReal_mul]
  have hre_rhs : ∀ ω : Ω,
      (((w ω : ℂ) * starRingEnd ℂ (Fn ω)) * Fn ω).re = w ω * ‖Fn ω‖ ^ 2 := fun ω => by
    rw [mul_assoc, Complex.re_ofReal_mul, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  simp_rw [hre_lhs, hre_rhs] at hre
  have hexp : ∀ ω : Ω, w ω * ‖Fm ω - Fn ω‖ ^ 2 =
      w ω * ‖Fm ω‖ ^ 2 + w ω * ‖Fn ω‖ ^ 2 -
        2 * (w ω * (starRingEnd ℂ (Fn ω) * Fm ω).re) := fun ω => by
    rw [norm_sub_sq_eq]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hre,
    mul_sub, Finset.sum_sub_distrib]
  ring

/-- A bounded stopping time with respect to a finite-partition filtration. -/
@[expose] public def IsFinStoppingTime {Ω : Type*} (P : ℕ → Ω → Finset Ω) (K : ℕ)
    (τ : Ω → ℕ) : Prop :=
  (∀ ω, τ ω ≤ K) ∧ ∀ n ω ω', ω' ∈ P n ω → (τ ω' ≤ n ↔ τ ω ≤ n)

private lemma IsFinStoppingTime.eq_iff {Ω : Type*} {P : ℕ → Ω → Finset Ω} {K : ℕ} {τ : Ω → ℕ}
    (hτ : IsFinStoppingTime P K τ) (href : ∀ n ω, P (n + 1) ω ⊆ P n ω) (n : ℕ)
    {ω ω' : Ω} (h : ω' ∈ P n ω) : τ ω' = n ↔ τ ω = n := by
  cases n with
  | zero => simpa only [Nat.le_zero] using hτ.2 0 ω ω' h
  | succ m =>
    have h1 := hτ.2 (m + 1) ω ω' h
    have h2 := hτ.2 m ω ω' (href m ω h)
    omega

private lemma IsFinStoppingTime.min_eq {Ω : Type*} {P : ℕ → Ω → Finset Ω} {K : ℕ} {τ : Ω → ℕ}
    (hτ : IsFinStoppingTime P K τ) (href : ∀ n ω, P (n + 1) ω ⊆ P n ω) (k : ℕ)
    {ω ω' : Ω} (h : ω' ∈ P k ω) : min k (τ ω') = min k (τ ω) := by
  by_cases hle : τ ω ≤ k
  · have hEq : τ ω' = τ ω :=
      (hτ.eq_iff href (τ ω) (filtration_subset_of_le href hle ω h)).mpr rfl
    rw [hEq]
  · have hle' : ¬ τ ω' ≤ k := mt (hτ.2 k ω ω' h).mp hle
    rw [min_eq_left (le_of_not_ge hle), min_eq_left (le_of_not_ge hle')]

/-- Weighted $L^2$ orthogonality for stopped finite-partition martingales. -/
public theorem sum_weighted_stopped_norm_sub_sq {Ω : Type*} [Fintype Ω] {P : ℕ → Ω → Finset Ω}
    (hP : ∀ n, IsFinPartition (P n)) (href : ∀ n ω, P (n + 1) ω ⊆ P n ω)
    (f : Ω → ℂ) {K : ℕ} {σ τ : Ω → ℕ}
    (hσ : IsFinStoppingTime P K σ) (hτ : IsFinStoppingTime P K τ) (hστ : ∀ ω, σ ω ≤ τ ω)
    {n₀ : ℕ} {w : Ω → ℝ} (hw : IsFinConstOn (P n₀) w) (hwsupp : ∀ ω, σ ω < n₀ → w ω = 0) :
    ∑ ω : Ω, w ω * ‖finCondAvg (P (τ ω)) f ω - finCondAvg (P (σ ω)) f ω‖ ^ 2 =
      ∑ ω : Ω, w ω * (‖finCondAvg (P (τ ω)) f ω‖ ^ 2 - ‖finCondAvg (P (σ ω)) f ω‖ ^ 2) := by
  classical
  let G : ℕ → Ω → ℂ := fun k ω =>
    finCondAvg (P (min k (τ ω))) f ω - finCondAvg (P (min k (σ ω))) f ω
  have hG_const : ∀ k, IsFinConstOn (P k) (G k) := fun k ω ω' h => by
    dsimp only [G]
    rw [hτ.min_eq href k h, hσ.min_eq href k h,
      isFinConstOn_finCondAvg (hP (min k (τ ω))) f ω ω'
        (filtration_subset_of_le href (min_le_left _ _) ω h),
      isFinConstOn_finCondAvg (hP (min k (σ ω))) f ω ω'
        (filtration_subset_of_le href (min_le_left _ _) ω h)]
  have hind : ∀ k : ℕ,
      ∑ ω : Ω, w ω * ‖G k ω‖ ^ 2 =
        ∑ ω : Ω, w ω * (‖finCondAvg (P (min k (τ ω))) f ω‖ ^ 2 -
          ‖finCondAvg (P (min k (σ ω))) f ω‖ ^ 2) := by
    intro k
    induction k with
    | zero => simp [G]
    | succ k ih =>
      let ind : Ω → ℝ := fun ω => if σ ω ≤ k ∧ k < τ ω then 1 else 0
      have hind_const : IsFinConstOn (P k) (fun ω => w ω * ind ω) := fun ω ω' h => by
        dsimp only [ind]
        have hσk := hσ.2 k ω ω' h
        have hτk := hτ.2 k ω ω' h
        by_cases hcond : σ ω ≤ k ∧ k < τ ω
        · have hcond' : σ ω' ≤ k ∧ k < τ ω' := ⟨hσk.mpr hcond.1, by omega⟩
          by_cases hkn : n₀ ≤ k
          · simp [hcond, hcond', hw ω ω' (filtration_subset_of_le href hkn ω h)]
          · simp [hwsupp ω (by omega), hwsupp ω' (by omega)]
        · have hcond' : ¬ (σ ω' ≤ k ∧ k < τ ω') := fun hc' => hcond ⟨hσk.mp hc'.1, by omega⟩
          simp [hcond, hcond']
      have hstep_G : ∀ ω : Ω,
          w ω * ‖G (k + 1) ω‖ ^ 2 - w ω * ‖G k ω‖ ^ 2 =
            w ω * ind ω * ‖finCondAvg (P (k + 1)) f ω - finCondAvg (P k) f ω‖ ^ 2 +
              2 * (((w ω * ind ω : ℝ) : ℂ) * starRingEnd ℂ (G k ω) *
                (finCondAvg (P (k + 1)) f ω - finCondAvg (P k) f ω)).re := by
        intro ω
        by_cases hcond : σ ω ≤ k ∧ k < τ ω
        · have hG1 : G (k + 1) ω = G k ω + (finCondAvg (P (k + 1)) f ω - finCondAvg (P k) f ω) := by
            simp only [G, min_eq_left (show k + 1 ≤ τ ω by omega),
              min_eq_left (show k ≤ τ ω by omega),
              min_eq_right (show σ ω ≤ k + 1 by omega), min_eq_right hcond.1]
            ring
          simp only [ind, hcond, and_self, ↓reduceIte, mul_one, hG1, norm_add_sq_eq, mul_assoc,
            Complex.re_ofReal_mul]
          ring
        · have hG1 : G (k + 1) ω = G k ω := by
            simp only [G]
            rcases le_or_gt (τ ω) k with hτle | hτgt
            · have hσle : σ ω ≤ k := (hστ ω).trans hτle
              rw [min_eq_right (hτle.trans (Nat.le_succ k)), min_eq_right hτle,
                min_eq_right (hσle.trans (Nat.le_succ k)), min_eq_right hσle]
            · have hσgt : k < σ ω := by omega
              rw [min_eq_left (show k + 1 ≤ τ ω by omega), min_eq_left (show k ≤ τ ω by omega),
                min_eq_left (show k + 1 ≤ σ ω by omega), min_eq_left (show k ≤ σ ω by omega)]
              ring
          simp [ind, hcond, hG1]
      have hcross0 : ∑ ω : Ω,
          (((w ω * ind ω : ℝ) : ℂ) * starRingEnd ℂ (G k ω) *
            (finCondAvg (P (k + 1)) f ω - finCondAvg (P k) f ω)).re = 0 := by
        rw [← Complex.re_sum]
        have hgc : IsFinConstOn (P k)
            (fun ω => ((w ω * ind ω : ℝ) : ℂ) * starRingEnd ℂ (G k ω)) := fun ω ω' h => by
          have hw' : w ω' * ind ω' = w ω * ind ω := hind_const ω ω' h
          dsimp only; rw [hw', hG_const k ω ω' h]
        have hdiff : ∑ ω : Ω, ((w ω * ind ω : ℝ) : ℂ) * starRingEnd ℂ (G k ω) *
            (finCondAvg (P (k + 1)) f ω - finCondAvg (P k) f ω) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have h1 := sum_mul_finCondAvg (hP k) hgc (finCondAvg (P (k + 1)) f)
          rw [finCondAvg_finCondAvg (hP k) (hP (k + 1)) (href k) f] at h1
          rw [← h1, sub_self]
        rw [hdiff, Complex.zero_re]
      have hstep_F : ∀ ω : Ω,
          w ω * (‖finCondAvg (P (min (k + 1) (τ ω))) f ω‖ ^ 2 -
            ‖finCondAvg (P (min (k + 1) (σ ω))) f ω‖ ^ 2) -
          w ω * (‖finCondAvg (P (min k (τ ω))) f ω‖ ^ 2 -
            ‖finCondAvg (P (min k (σ ω))) f ω‖ ^ 2) =
          w ω * ind ω * (‖finCondAvg (P (k + 1)) f ω‖ ^ 2 - ‖finCondAvg (P k) f ω‖ ^ 2) := by
        intro ω
        by_cases hcond : σ ω ≤ k ∧ k < τ ω
        · simp only [ind, hcond, and_self, ↓reduceIte, mul_one,
            min_eq_left (show k + 1 ≤ τ ω by omega), min_eq_left (show k ≤ τ ω by omega),
            min_eq_right (show σ ω ≤ k + 1 by omega), min_eq_right hcond.1]
          ring
        · simp only [ind, hcond, ↓reduceIte, mul_zero, zero_mul]
          rcases le_or_gt (τ ω) k with hτle | hτgt
          · have hσle : σ ω ≤ k := (hστ ω).trans hτle
            rw [min_eq_right (hτle.trans (Nat.le_succ k)), min_eq_right hτle,
              min_eq_right (hσle.trans (Nat.le_succ k)), min_eq_right hσle, sub_self]
          · have hσgt : k < σ ω := by omega
            rw [min_eq_left (show k + 1 ≤ τ ω by omega), min_eq_left (show k ≤ τ ω by omega),
              min_eq_left (show k + 1 ≤ σ ω by omega), min_eq_left (show k ≤ σ ω by omega)]
            ring
      have hsumG : ∑ ω : Ω, w ω * ‖G (k + 1) ω‖ ^ 2 - ∑ ω : Ω, w ω * ‖G k ω‖ ^ 2 =
          ∑ ω : Ω, (w ω * ind ω) * ‖finCondAvg (P (k + 1)) f ω - finCondAvg (P k) f ω‖ ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [hstep_G, Finset.sum_add_distrib, ← Finset.mul_sum, hcross0, mul_zero, add_zero]
      have hsumF :
          ∑ ω : Ω, w ω * (‖finCondAvg (P (min (k + 1) (τ ω))) f ω‖ ^ 2 -
            ‖finCondAvg (P (min (k + 1) (σ ω))) f ω‖ ^ 2) -
          ∑ ω : Ω, w ω * (‖finCondAvg (P (min k (τ ω))) f ω‖ ^ 2 -
            ‖finCondAvg (P (min k (σ ω))) f ω‖ ^ 2) =
          ∑ ω : Ω, (w ω * ind ω) *
            (‖finCondAvg (P (k + 1)) f ω‖ ^ 2 - ‖finCondAvg (P k) f ω‖ ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ => hstep_F ω
      have horth := sum_weighted_norm_sub_sq hP href f (Nat.le_succ k) hind_const
      linarith
  simpa only [G, min_eq_right (hτ.1 _), min_eq_right (hσ.1 _)] using hind K

end FinitePartitionBasics

/-! ### 2. Doob's $L^p$ Maximal Inequality and Garsia–Neveu on Finite Filtrations -/

section DoobAndGarsiaNeveu

/-- Doob's $L^p$ maximal inequality on a finite filtration for $1 < p < \infty$. -/
public theorem finite_doob_maximal_rpow_le {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {P : ℕ → Ω → Finset Ω} (hP : ∀ n, IsFinPartition (P n))
    (href : ∀ n ω, P (n + 1) ω ⊆ P n ω) (f : Ω → ℂ) (K : ℕ) {p : ℝ} (hp : 1 < p) :
    ∑ ω : Ω, (Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
        (fun n => ‖finCondAvg (P n) f ω‖)) ^ p ≤
      (p / (p - 1)) ^ p * ∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p := by
  classical
  let U : Ω → ℝ := fun ω =>
    Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
      (fun n => ‖finCondAvg (P n) f ω‖)
  let V : Ω → ℝ := fun ω => ‖finCondAvg (P K) f ω‖
  have hU_nn : ∀ ω, 0 ≤ U ω := fun ω =>
    (norm_nonneg _).trans (Finset.le_sup' (f := fun n => ‖finCondAvg (P n) f ω‖)
      (Finset.mem_range.mpr (Nat.succ_pos K)))
  have htail : ∀ ε : ℝ≥0,
      (ε : ℝ≥0∞) * Measure.count {ω : Ω | (ε : ℝ) ≤ U ω} ≤
        ENNReal.ofReal (∫ ω in {ω : Ω | (ε : ℝ) ≤ U ω}, V ω ∂Measure.count) := by
    intro ε
    let S : Finset Ω := Finset.univ.filter fun ω => (ε : ℝ) ≤ U ω
    have hset : {ω : Ω | (ε : ℝ) ≤ U ω} = (S : Set Ω) := by ext ω; simp [S]
    have hVint : IntegrableOn V (S : Set Ω) Measure.count := Integrable.of_finite.integrableOn
    rw [hset, Measure.count_apply_finset, setIntegral_finset S hVint]
    have hsumV : ∑ ω ∈ S, Measure.count.real {ω} • V ω = ∑ ω ∈ S, V ω :=
      Finset.sum_congr rfl fun ω _ => by simp [Measure.real_def]
    rw [hsumV, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul ε.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    let hit : ℕ → Ω → Prop := fun n ω =>
      (ε : ℝ) ≤ ‖finCondAvg (P n) f ω‖ ∧ ∀ m < n, ‖finCondAvg (P m) f ω‖ < (ε : ℝ)
    have hhit_const : ∀ n, IsFinConstOn (P n) (fun ω => if hit n ω then (1 : ℝ) else 0) := by
      intro n ω ω' h
      have hiff : hit n ω ↔ hit n ω' := by
        constructor <;> intro ⟨h1, h2⟩
        · refine ⟨?_, fun m hm => ?_⟩
          · rwa [isFinConstOn_finCondAvg (hP n) f ω ω' h]
          · rw [isFinConstOn_finCondAvg (hP m) f ω ω' (filtration_subset_of_le href hm.le ω h)]
            exact h2 m hm
        · refine ⟨?_, fun m hm => ?_⟩
          · rwa [← isFinConstOn_finCondAvg (hP n) f ω ω' h]
          · rw [← isFinConstOn_finCondAvg (hP m) f ω ω' (filtration_subset_of_le href hm.le ω h)]
            exact h2 m hm
      dsimp only
      by_cases hh : hit n ω
      · simp [hh, hiff.mp hh]
      · simp [hh, hiff.not.mp hh]
    have hS_ind : ∀ ω : Ω,
        (if ω ∈ S then (1 : ℝ) else 0) =
          ∑ n ∈ Finset.range (K + 1), if hit n ω then (1 : ℝ) else 0 := by
      intro ω
      by_cases hω : ω ∈ S
      · simp only [hω, ↓reduceIte]
        have hex : ∃ n ∈ Finset.range (K + 1), (ε : ℝ) ≤ ‖finCondAvg (P n) f ω‖ := by
          obtain ⟨n, hn, hEq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
            (fun n => ‖finCondAvg (P n) f ω‖)
          exact ⟨n, hn, hEq ▸ (Finset.mem_filter.mp hω).2⟩
        have hexN : ∃ n, (ε : ℝ) ≤ ‖finCondAvg (P n) f ω‖ :=
          let ⟨n, _, hn⟩ := hex; ⟨n, hn⟩
        let n₀ := Nat.find hexN
        have hn₀_le : n₀ ≤ K := by
          obtain ⟨n, hn, hle⟩ := hex
          exact (Nat.find_min' hexN hle).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
        have hhit0 : hit n₀ ω :=
          ⟨Nat.find_spec hexN, fun m hm => lt_of_not_ge (Nat.find_min hexN hm)⟩
        rw [Finset.sum_eq_single n₀]
        · simp [hhit0]
        · intro n _ hne
          have hno : ¬ hit n ω := fun hn => hne <| by
            rcases lt_trichotomy n n₀ with hlt | rfl | hgt
            · exact (lt_irrefl _ (lt_of_le_of_lt hn.1 (hhit0.2 n hlt))).elim
            · rfl
            · exact (lt_irrefl _ (lt_of_le_of_lt hhit0.1 (hn.2 n₀ hgt))).elim
          simp [hno]
        · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hn₀_le))).elim
      · simp only [hω, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun n hn => ?_
        have hno : ¬ hit n ω := fun hhit => hω <| Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hhit.1.trans (Finset.le_sup' (f := fun m => ‖finCondAvg (P m) f ω‖) hn)⟩
        simp [hno]
    have hcard : (ε : ℝ) * (S.card : ℝ) =
        ∑ n ∈ Finset.range (K + 1), ∑ ω : Ω, (if hit n ω then (1 : ℝ) else 0) * (ε : ℝ) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← hS_ind, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, mul_comm]
    have hVsum : ∑ ω ∈ S, V ω =
        ∑ n ∈ Finset.range (K + 1), ∑ ω : Ω, (if hit n ω then (1 : ℝ) else 0) * V ω := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← hS_ind, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
        Finset.univ_inter]
    rw [hcard, hVsum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnK : n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    calc ∑ ω : Ω, (if hit n ω then (1 : ℝ) else 0) * (ε : ℝ)
        ≤ ∑ ω : Ω, (if hit n ω then (1 : ℝ) else 0) * ‖finCondAvg (P n) f ω‖ :=
          Finset.sum_le_sum fun ω _ => by
            by_cases hh : hit n ω
            · simp only [hh, ↓reduceIte, one_mul]; exact hh.1
            · simp only [hh, ↓reduceIte, zero_mul, le_rfl]
      _ = ∑ ω : Ω, (if hit n ω then (1 : ℝ) else 0) *
            ‖finCondAvg (P n) (finCondAvg (P K) f) ω‖ := by
          rw [finCondAvg_finCondAvg (hP n) (hP K) (filtration_subset_of_le href hnK) f]
      _ ≤ ∑ ω : Ω, (if hit n ω then (1 : ℝ) else 0) * V ω :=
          sum_mul_norm_finCondAvg_le (hP n) (fun ω => by split_ifs <;> norm_num)
            (hhit_const n) (finCondAvg (P K) f)
  have hfin_Lp : ∀ (W : Ω → ℝ), MemLp W (ENNReal.ofReal p) Measure.count := fun _ =>
    MemLp.of_discrete
  have hmain := integral_rpow_le_of_mul_measure_ge_le_setIntegral (μ := Measure.count) hp
    (.of_forall hU_nn) (.of_forall fun _ => norm_nonneg _)
    (hfin_Lp U) (hfin_Lp V) htail
  simpa only [integral_count] using hmain

private lemma rpow_sub_rpow_le_mul_rpow_sub {q a b : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ q - a ^ q ≤ q * b ^ (q - 1) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun t : ℝ => t ^ q) (Icc a b) :=
    fun t _ => (Real.continuousAt_rpow_const t q (Or.inr (by linarith))).continuousWithinAt
  have hdiff : ∀ t ∈ Ioo a b, HasDerivAt (fun x : ℝ => x ^ q) (q * t ^ (q - 1)) t :=
    fun t ht => Real.hasDerivAt_rpow_const (Or.inl (ha.trans_lt ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ q)
    (fun t => q * t ^ (q - 1)) hlt hcont hdiff
  have hba : 0 < b - a := sub_pos.mpr hlt
  have heq : b ^ q - a ^ q = q * c ^ (q - 1) * (b - a) := by
    field_simp [hba.ne'] at hslope; linarith
  rw [heq]
  have hcb : c ^ (q - 1) ≤ b ^ (q - 1) :=
    Real.rpow_le_rpow (ha.trans hc.1.le) hc.2.le (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcb (by linarith)) hba.le

/-- **Finite-space Garsia–Neveu lemma** ($q > 1$). -/
public theorem garsia_neveu_finite {Ω : Type*} [Fintype Ω] {N : ℕ} {q : ℝ} (hq : 1 < q)
    (A : ℕ → Ω → ℝ) (W D : Ω → ℝ)
    (hA0 : ∀ ω, A 0 ω = 0) (hAmono : ∀ k < N, ∀ ω, A k ω ≤ A (k + 1) ω)
    (hD : ∀ k < N, ∀ ω, A (k + 1) ω - A k ω ≤ D ω)
    (hW0 : ∀ ω, 0 ≤ W ω) (hD0 : ∀ ω, 0 ≤ D ω)
    (hcond : ∀ k < N,
      ∑ ω : Ω, (A (k + 1) ω ^ (q - 1) - A k ω ^ (q - 1)) * (A N ω - A (k + 1) ω) ≤
        ∑ ω : Ω, (A (k + 1) ω ^ (q - 1) - A k ω ^ (q - 1)) * W ω) :
    (∑ ω : Ω, A N ω ^ q) ^ (1 / q) ≤ q * (∑ ω : Ω, (W ω + D ω) ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hAnn : ∀ k ≤ N, ∀ ω, 0 ≤ A k ω := by
    intro k hk ω
    induction k with
    | zero => rw [hA0 ω]
    | succ m ih => exact (ih (by omega)).trans (hAmono m (by omega) ω)
  have habel : ∀ ω : Ω,
      ∑ k ∈ Finset.range N, A (k + 1) ω ^ (q - 1) * (A (k + 1) ω - A k ω) =
        ∑ k ∈ Finset.range N,
          (A (k + 1) ω ^ (q - 1) - A k ω ^ (q - 1)) * (A N ω - A k ω) := by
    intro ω
    have htele : ∀ m ≤ N,
        ∑ k ∈ Finset.range m, A (k + 1) ω ^ (q - 1) * (A (k + 1) ω - A k ω) =
          (∑ k ∈ Finset.range m,
            (A (k + 1) ω ^ (q - 1) - A k ω ^ (q - 1)) * (A N ω - A k ω)) -
            A m ω ^ (q - 1) * (A N ω - A m ω) := by
      intro m hm
      induction m with
      | zero => simp [hA0 ω, Real.zero_rpow hq1.ne']
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]; ring
    simpa only [sub_self, mul_zero, sub_zero] using htele N le_rfl
  have hsum_le : ∑ ω : Ω, A N ω ^ q ≤ q * ∑ ω : Ω, A N ω ^ (q - 1) * (W ω + D ω) := by
    calc ∑ ω : Ω, A N ω ^ q
        ≤ ∑ ω : Ω, q * ∑ k ∈ Finset.range N,
            (A (k + 1) ω ^ (q - 1) - A k ω ^ (q - 1)) * (A N ω - A k ω) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [← habel ω, Finset.mul_sum,
            show A N ω ^ q = ∑ k ∈ Finset.range N, (A (k + 1) ω ^ q - A k ω ^ q) by
              rw [Finset.sum_range_sub (fun k => A k ω ^ q) N, hA0 ω, Real.zero_rpow hq0.ne',
                sub_zero]]
          exact Finset.sum_le_sum fun k hk => by
            simpa only [mul_assoc] using rpow_sub_rpow_le_mul_rpow_sub hq
              (hAnn k (Finset.mem_range.mp hk).le ω) (hAmono k (Finset.mem_range.mp hk) ω)
      _ = q * ∑ k ∈ Finset.range N, ∑ ω : Ω,
            (A (k + 1) ω ^ (q - 1) - A k ω ^ (q - 1)) * (A N ω - A k ω) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ q * ∑ k ∈ Finset.range N, ∑ ω : Ω,
            (A (k + 1) ω ^ (q - 1) - A k ω ^ (q - 1)) * (W ω + D ω) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) hq0.le
          have hkN : k < N := Finset.mem_range.mp hk
          have hsplit : ∀ ω : Ω,
              (A (k + 1) ω ^ (q - 1) - A k ω ^ (q - 1)) * (A N ω - A k ω) =
                (A (k + 1) ω ^ (q - 1) - A k ω ^ (q - 1)) * (A N ω - A (k + 1) ω) +
                (A (k + 1) ω ^ (q - 1) - A k ω ^ (q - 1)) * (A (k + 1) ω - A k ω) := fun _ => by
            ring
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib]
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib]
          refine add_le_add (hcond k hkN) (Finset.sum_le_sum fun ω _ => ?_)
          exact mul_le_mul_of_nonneg_left (hD k hkN ω)
            (sub_nonneg.mpr (Real.rpow_le_rpow (hAnn k hkN.le ω) (hAmono k hkN ω) hq1.le))
      _ = q * ∑ ω : Ω, A N ω ^ (q - 1) * (W ω + D ω) := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.sum_mul, Finset.sum_range_sub (fun k => A k ω ^ (q - 1)) N, hA0 ω,
            Real.zero_rpow hq1.ne', sub_zero]
  let q' : ℝ := q / (q - 1)
  have hconj : q'.HolderConjugate q := ((Real.holderConjugate_iff_eq_conjExponent hq).mpr rfl).symm
  have hholder : ∑ ω : Ω, A N ω ^ (q - 1) * (W ω + D ω) ≤
      (∑ ω : Ω, A N ω ^ q) ^ (1 / q') * (∑ ω : Ω, (W ω + D ω) ^ q) ^ (1 / q) := by
    have hpow : ∀ ω : Ω, (A N ω ^ (q - 1)) ^ q' = A N ω ^ q := fun ω => by
      rw [← Real.rpow_mul (hAnn N le_rfl ω)]; congr 1; dsimp [q']; field_simp [hq1.ne']
    have hinner := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun ω => A N ω ^ (q - 1)) (fun ω => W ω + D ω) hconj
    have htabs : ∀ ω : Ω, |A N ω ^ (q - 1)| = A N ω ^ (q - 1) ∧ |W ω + D ω| = W ω + D ω :=
      fun ω => ⟨abs_of_nonneg (Real.rpow_nonneg (hAnn N le_rfl ω) _),
        abs_of_nonneg (add_nonneg (hW0 ω) (hD0 ω))⟩
    refine hinner.trans_eq ?_
    congr 2
    · exact Finset.sum_congr rfl fun ω _ => by rw [(htabs ω).1, hpow ω]
    · exact Finset.sum_congr rfl fun ω _ => by rw [(htabs ω).2]
  set S : ℝ := ∑ ω : Ω, A N ω ^ q
  set T : ℝ := ∑ ω : Ω, (W ω + D ω) ^ q
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun ω _ => Real.rpow_nonneg (hAnn N le_rfl ω) _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun ω _ =>
    Real.rpow_nonneg (add_nonneg (hW0 ω) (hD0 ω)) _
  rcases eq_or_lt_of_le hS0 with hSzero | hSpos
  · rw [← hSzero, Real.zero_rpow (one_div_pos.mpr hq0).ne']
    exact mul_nonneg hq0.le (Real.rpow_nonneg hT0 _)
  have hcomb : S ≤ q * S ^ (1 / q') * T ^ (1 / q) := by
    calc S ≤ q * (S ^ (1 / q') * T ^ (1 / q)) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left hholder hq0.le)
      _ = q * S ^ (1 / q') * T ^ (1 / q) := by ring
  have hsplitS : S = S ^ (1 / q) * S ^ (1 / q') := by
    rw [← Real.rpow_add hSpos]
    have hinv := hconj.inv_add_inv_eq_one
    rw [← one_div, ← one_div] at hinv
    rw [add_comm, hinv, Real.rpow_one]
  have hSp' : 0 < S ^ (1 / q') := Real.rpow_pos_of_pos hSpos _
  rw [hsplitS] at hcomb
  nlinarith

/-- Shared Minkowski + Doob combination converting a Garsia–Neveu bound with
`W = c * ‖F K‖²` and `D = (2 M)²` into a clean $L^p$ bound ($p > 2$). -/
private lemma garsia_neveu_doob_combine {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {P : ℕ → Ω → Finset Ω} (hP : ∀ n, IsFinPartition (P n))
    (href : ∀ n ω, P (n + 1) ω ⊆ P n ω) (f : Ω → ℂ) (K : ℕ) {p c : ℝ} (hp : 2 < p) (hc : 1 ≤ c)
    {AN : Ω → ℝ} (hAN0 : ∀ ω, 0 ≤ AN ω)
    (hgn : (∑ ω : Ω, AN ω ^ (p / 2)) ^ (1 / (p / 2)) ≤
      (p / 2) * (∑ ω : Ω, (c * ‖finCondAvg (P K) f ω‖ ^ 2 +
        (2 * Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
          (fun n => ‖finCondAvg (P n) f ω‖)) ^ 2) ^ (p / 2)) ^ (1 / (p / 2))) :
    ∑ ω : Ω, AN ω ^ (p / 2) ≤
      (c * p * (1 + 2 * (p / (p - 1)))) ^ p * ∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p := by
  let q : ℝ := p / 2
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hc0 : 0 < c := by linarith
  have hq : 1 < q := by dsimp [q]; linarith
  have hq0 : 0 < q := by linarith
  let M : Ω → ℝ := fun ω =>
    Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
      (fun n => ‖finCondAvg (P n) f ω‖)
  let W : Ω → ℝ := fun ω => c * ‖finCondAvg (P K) f ω‖ ^ 2
  let D : Ω → ℝ := fun ω => (2 * M ω) ^ 2
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω =>
    (norm_nonneg _).trans (Finset.le_sup' (f := fun n => ‖finCondAvg (P n) f ω‖)
      (Finset.mem_range.mpr (Nat.succ_pos K)))
  have hW0 : ∀ ω, 0 ≤ W ω := fun _ => mul_nonneg hc0.le (sq_nonneg _)
  have hD0 : ∀ ω, 0 ≤ D ω := fun _ => sq_nonneg _
  have hmink : (∑ ω : Ω, (W ω + D ω) ^ q) ^ (1 / q) ≤
      (∑ ω : Ω, W ω ^ q) ^ (1 / q) + (∑ ω : Ω, D ω ^ q) ^ (1 / q) := by
    have h := Real.Lp_add_le Finset.univ W D hq.le
    simp_rw [abs_of_nonneg (hW0 _), abs_of_nonneg (hD0 _),
      abs_of_nonneg (add_nonneg (hW0 _) (hD0 _))] at h
    exact h
  have hWq : (∑ ω : Ω, W ω ^ q) ^ (1 / q) =
      c * (∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p) ^ (1 / q) := by
    have heq : ∑ ω : Ω, W ω ^ q = c ^ q * ∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp [W, q]
      rw [Real.mul_rpow hc0.le (sq_nonneg _), ← Real.rpow_two,
        ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (p / 2) = p by ring]
    rw [heq, Real.mul_rpow (Real.rpow_nonneg hc0.le _) (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul hc0.le,
      mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hDq : (∑ ω : Ω, D ω ^ q) ^ (1 / q) ≤
      (2 * (p / (p - 1))) ^ 2 * (∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p) ^ (1 / q) := by
    have heq : ∑ ω : Ω, D ω ^ q = (2 : ℝ) ^ p * ∑ ω : Ω, M ω ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp [D, q]
      rw [← Real.rpow_two, ← Real.rpow_mul (mul_nonneg zero_le_two (hM0 ω)),
        show (2 : ℝ) * (p / 2) = p by ring, Real.mul_rpow zero_le_two (hM0 ω)]
    rw [heq]
    have hdoob := finite_doob_maximal_rpow_le hP href f K hp1
    have hstep : (2 : ℝ) ^ p * ∑ ω : Ω, M ω ^ p ≤
        (2 * (p / (p - 1))) ^ p * ∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p := by
      rw [Real.mul_rpow zero_le_two (div_nonneg hp0.le hp1_pos.le), mul_assoc]
      exact mul_le_mul_of_nonneg_left hdoob (by positivity)
    calc ((2 : ℝ) ^ p * ∑ ω : Ω, M ω ^ p) ^ (1 / q)
        ≤ ((2 * (p / (p - 1))) ^ p * ∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p) ^ (1 / q) :=
          Real.rpow_le_rpow (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
            Real.rpow_nonneg (hM0 _) _)) hstep (by positivity)
      _ = (2 * (p / (p - 1))) ^ 2 * (∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p) ^ (1 / q) := by
          rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Finset.sum_nonneg fun _ _ =>
            Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (by positivity),
            show p * (1 / q) = (2 : ℝ) by dsimp [q]; field_simp [hp0.ne'], Real.rpow_two]
  have hconst : q * (c + (2 * (p / (p - 1))) ^ 2) ≤ (c * p * (1 + 2 * (p / (p - 1)))) ^ 2 := by
    set r : ℝ := p / (p - 1)
    have hr : 0 ≤ r := div_nonneg hp0.le hp1_pos.le
    have h1 : q * c ≤ c ^ 2 * p ^ 2 := by
      dsimp [q]; nlinarith [sq_nonneg (c - 1), sq_nonneg (p - 2)]
    have h2 : q * (2 * r) ^ 2 ≤ c ^ 2 * p ^ 2 * (2 * r) ^ 2 := by
      have hqp : q ≤ c ^ 2 * p ^ 2 := by
        dsimp [q]; nlinarith [sq_nonneg (c - 1), sq_nonneg (p - 2)]
      exact mul_le_mul_of_nonneg_right hqp (sq_nonneg _)
    have hexp : (c * p * (1 + 2 * r)) ^ 2 =
        c ^ 2 * p ^ 2 + c ^ 2 * p ^ 2 * (2 * r) ^ 2 + 4 * c ^ 2 * p ^ 2 * r := by ring
    rw [hexp]
    have hcross : 0 ≤ 4 * c ^ 2 * p ^ 2 * r := by positivity
    linarith
  have hcomb : (∑ ω : Ω, AN ω ^ q) ^ (1 / q) ≤
      (c * p * (1 + 2 * (p / (p - 1)))) ^ 2 *
        (∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p) ^ (1 / q) := by
    calc (∑ ω : Ω, AN ω ^ q) ^ (1 / q)
        ≤ q * ((∑ ω : Ω, W ω ^ q) ^ (1 / q) + (∑ ω : Ω, D ω ^ q) ^ (1 / q)) :=
          hgn.trans (mul_le_mul_of_nonneg_left hmink hq0.le)
      _ ≤ q * (c * (∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p) ^ (1 / q) +
            (2 * (p / (p - 1))) ^ 2 * (∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p) ^ (1 / q)) := by
          rw [hWq]; gcongr
      _ = q * (c + (2 * (p / (p - 1))) ^ 2) *
            (∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p) ^ (1 / q) := by ring
      _ ≤ (c * p * (1 + 2 * (p / (p - 1)))) ^ 2 *
            (∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p) ^ (1 / q) :=
          mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _)
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (Finset.sum_nonneg fun ω _ => Real.rpow_nonneg (hAN0 ω) _) _) hcomb hq0.le
  rw [← Real.rpow_mul (Finset.sum_nonneg fun ω _ => Real.rpow_nonneg (hAN0 ω) _),
    one_div_mul_cancel hq0.ne', Real.rpow_one,
    Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (norm_nonneg _) _) _),
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hq0.ne', Real.rpow_one, ← Real.rpow_two,
    ← Real.rpow_mul (by positivity), show (2 : ℝ) * q = p by dsimp [q]; ring] at hpow
  exact hpow

end DoobAndGarsiaNeveu

/-! ### 3. Finite-Space Martingale Jump and Oscillation Inequalities ($2 \le p < \infty$) -/

section FiniteJumpAndOscillation

/-- Greedy $\lambda$-jump stopping times along a sequence `a : ℕ → ℂ` on `Iic K`. -/
private noncomputable def greedyStop (K : ℕ) (lam : ℝ) (a : ℕ → ℂ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    let t := greedyStop K lam a m
    @dite ℕ (∃ n, t < n ∧ n ≤ K ∧ lam < ‖a n - a t‖) (Classical.dec _)
      (fun h => @Nat.find _ (fun _ => Classical.dec _) h) (fun _ => K)

private lemma greedyStop_zero (K : ℕ) (lam : ℝ) (a : ℕ → ℂ) :
    greedyStop K lam a 0 = 0 := rfl

private lemma greedyStop_le (K : ℕ) (lam : ℝ) (a : ℕ → ℂ) (m : ℕ) :
    greedyStop K lam a m ≤ K := by
  induction m with
  | zero => exact Nat.zero_le K
  | succ m _ =>
    simp only [greedyStop]
    split_ifs with h
    · exact (@Nat.find_spec _ (fun _ => Classical.dec _) h).2.1
    · exact le_rfl

private lemma greedyStop_le_succ (K : ℕ) (lam : ℝ) (a : ℕ → ℂ) (m : ℕ) :
    greedyStop K lam a m ≤ greedyStop K lam a (m + 1) := by
  simp only [greedyStop]
  split_ifs with h
  · exact (@Nat.find_spec _ (fun _ => Classical.dec _) h).1.le
  · exact greedyStop_le K lam a m

private lemma greedyStop_eq_K (K : ℕ) (lam : ℝ) (a : ℕ → ℂ) : greedyStop K lam a K = K := by
  have hstep : ∀ m ≤ K, m ≤ greedyStop K lam a m ∨ greedyStop K lam a m = K := by
    intro m _; induction m with
    | zero => exact Or.inl le_rfl
    | succ m ih =>
      rcases ih (by omega) with hm | hK
      · simp only [greedyStop]
        split_ifs with h
        · exact Or.inl (Nat.succ_le_of_lt (hm.trans_lt
            (@Nat.find_spec _ (fun _ => Classical.dec _) h).1))
        · exact Or.inr rfl
      · refine Or.inr (le_antisymm (greedyStop_le K lam a (m + 1)) ?_)
        calc K = greedyStop K lam a m := hK.symm
          _ ≤ greedyStop K lam a (m + 1) := greedyStop_le_succ K lam a m
  rcases hstep K le_rfl with h | h
  · exact le_antisymm (greedyStop_le K lam a K) h
  · exact h

private lemma jumpCounting_Iic_le_greedy (K : ℕ) {lam : ℝ} (hlam : 0 < lam) (a : ℕ → ℂ) :
    ((jumpCountingFunction (Iic K) (2 * lam) a).toENNReal) ≤
      ENNReal.ofReal ((lam ^ 2)⁻¹ * ∑ m ∈ Finset.range K,
        ‖a (greedyStop K lam a (m + 1)) - a (greedyStop K lam a m)‖ ^ 2) := by
  classical
  let τ := greedyStop K lam a
  have hτ_K : τ K = K := greedyStop_eq_K K lam a
  have hchain : ∀ (J : ℕ) (s t : Fin J → ℕ), IsJumpChain (Iic K) (2 * lam) a J s t →
      (J : ℝ) * lam ^ 2 ≤ ∑ m ∈ Finset.range K, ‖a (τ (m + 1)) - a (τ m)‖ ^ 2 := by
    intro J s t hc
    have hex_m : ∀ j : Fin J,
        ∃ m < K, s j < τ (m + 1) ∧ τ (m + 1) ≤ t j ∧ lam < ‖a (τ (m + 1)) - a (τ m)‖ := by
      intro j
      have hset : (Finset.filter (fun m => τ m ≤ s j) (Finset.range (K + 1))).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos K), Nat.zero_le _⟩⟩
      let m := (Finset.filter (fun m => τ m ≤ s j) (Finset.range (K + 1))).max' hset
      have hm_mem := Finset.max'_mem _ hset
      have hm_leK : m ≤ K :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
      have hτm_le : τ m ≤ s j := (Finset.mem_filter.mp hm_mem).2
      have hm_ltK : m < K := by
        by_contra hge
        have hmK : m = K := by omega
        have hKs : K ≤ s j := by rw [← hτ_K, ← hmK]; exact hτm_le
        have htK : t j ≤ K := (hc.1 j).2
        have hst : s j < t j := hc.2.1 j
        omega
      have hs_lt : s j < τ (m + 1) := by
        by_contra hle
        have hmem1 : m + 1 ∈ Finset.filter (fun r => τ r ≤ s j) (Finset.range (K + 1)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_of_not_gt hle⟩
        have hle_m : m + 1 ≤ m := Finset.le_max' _ _ hmem1
        omega
      have hjump_st : lam < ‖a (s j) - a (τ m)‖ ∨ lam < ‖a (t j) - a (τ m)‖ := by
        by_contra hboth
        push Not at hboth
        have htri : ‖a (t j) - a (s j)‖ ≤ ‖a (t j) - a (τ m)‖ + ‖a (s j) - a (τ m)‖ := by
          calc ‖a (t j) - a (s j)‖ = ‖(a (t j) - a (τ m)) - (a (s j) - a (τ m))‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        linarith [hc.2.2.2 j]
      have hex_trig : ∃ n, τ m < n ∧ n ≤ K ∧ lam < ‖a n - a (τ m)‖ := by
        rcases hjump_st with hs | ht
        · rcases eq_or_lt_of_le hτm_le with heq | hlt
          · rw [heq, sub_self, norm_zero] at hs; linarith
          · exact ⟨s j, hlt, (hc.1 j).1, hs⟩
        · exact ⟨t j, hτm_le.trans_lt (hc.2.1 j), (hc.1 j).2, ht⟩
      have hτm1_eq : τ (m + 1) = @Nat.find _ (fun _ => Classical.dec _) hex_trig := by
        dsimp only [τ, greedyStop]
        split_ifs with h
        · rfl
        · exact (h hex_trig).elim
      have hτm1_le_t : τ (m + 1) ≤ t j := by
        rw [hτm1_eq]
        rcases hjump_st with hs | ht
        · rcases eq_or_lt_of_le hτm_le with heq | hlt
          · rw [heq, sub_self, norm_zero] at hs; linarith
          · exact (@Nat.find_min' _ (fun _ => Classical.dec _) hex_trig _
              ⟨hlt, (hc.1 j).1, hs⟩).trans (hc.2.1 j).le
        · exact @Nat.find_min' _ (fun _ => Classical.dec _) hex_trig _
            ⟨hτm_le.trans_lt (hc.2.1 j), (hc.1 j).2, ht⟩
      have hspec := @Nat.find_spec _ (fun _ => Classical.dec _) hex_trig
      rw [← hτm1_eq] at hspec
      exact ⟨m, hm_ltK, hs_lt, hτm1_le_t, hspec.2.2⟩
    choose φ hφ_lt hφ_s hφ_t hφ_jump using hex_m
    have hφ_inj : Function.Injective φ := fun j₁ j₂ hEq => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hφ_t j₁; have := hc.2.2.1 j₁ j₂ hlt; have := hφ_s j₂; rw [hEq] at *; omega
      · have := hφ_t j₂; have := hc.2.2.1 j₂ j₁ hgt; have := hφ_s j₁; rw [hEq] at *; omega
    let S : Finset ℕ := Finset.univ.image φ
    have hSsub : S ⊆ Finset.range K := fun m hm => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (hφ_lt j)
    have hScard : S.card = J := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
    calc (J : ℝ) * lam ^ 2 = ∑ _m ∈ S, lam ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hScard]
      _ ≤ ∑ m ∈ S, ‖a (τ (m + 1)) - a (τ m)‖ ^ 2 := Finset.sum_le_sum fun m hm => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
          exact pow_le_pow_left₀ hlam.le (hφ_jump j).le 2
      _ ≤ ∑ m ∈ Finset.range K, ‖a (τ (m + 1)) - a (τ m)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => sq_nonneg _
  rw [jumpCountingFunction_def]
  have htoE : ∀ x : ℕ∞, x.toENNReal ≤
      ENNReal.ofReal ((lam ^ 2)⁻¹ * ∑ m ∈ Finset.range K, ‖a (τ (m + 1)) - a (τ m)‖ ^ 2) ↔
      ∀ n : ℕ, (n : ℕ∞) ≤ x → (n : ℝ≥0∞) ≤
        ENNReal.ofReal ((lam ^ 2)⁻¹ * ∑ m ∈ Finset.range K, ‖a (τ (m + 1)) - a (τ m)‖ ^ 2) := by
    intro x; cases x with
    | top =>
      simp only [ENat.toENNReal_top, top_le_iff, le_top, true_implies]
      refine ⟨fun h _ => h ▸ le_top, fun h => by
        by_contra hne; obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne; exact (not_le_of_gt hn) (h n)⟩
    | coe k =>
      simp only [ENat.toENNReal_coe, Nat.cast_le]
      exact ⟨fun h n hn => (Nat.cast_le.mpr hn).trans h, fun h => h k le_rfl⟩
  rw [htoE]
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have hlt : ∃ J ≥ 1, ∃ s t : Fin J → ℕ, IsJumpChain (Iic K) (2 * lam) a J s t ∧ n ≤ J := by
    by_contra hno; push Not at hno
    have hsup_le : (⨆ (J : ℕ) (_ : 1 ≤ J) (s : Fin J → ℕ) (t : Fin J → ℕ)
        (_ : IsJumpChain (Iic K) (2 * lam) a J s t), (J : ℕ∞)) ≤ ((n - 1 : ℕ) : ℕ∞) :=
      iSup_le fun J => iSup_le fun hJ => iSup_le fun s => iSup_le fun t =>
        iSup_le fun hc => Nat.cast_le.mpr (Nat.le_sub_one_of_lt (hno J hJ s t hc))
    have hcontr := hn.trans hsup_le
    rw [Nat.cast_le] at hcontr; omega
  obtain ⟨J, _, s, t, hc, hnJ⟩ := hlt
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  calc (n : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hnJ
    _ = (lam ^ 2)⁻¹ * ((J : ℝ) * lam ^ 2) := by field_simp [hlam2.ne']
    _ ≤ (lam ^ 2)⁻¹ * ∑ m ∈ Finset.range K, ‖a (τ (m + 1)) - a (τ m)‖ ^ 2 := by
        gcongr; exact hchain J s t hc

private lemma isFinStoppingTime_greedy {Ω : Type*} {P : ℕ → Ω → Finset Ω}
    (hP : ∀ n, IsFinPartition (P n)) (href : ∀ n ω, P (n + 1) ω ⊆ P n ω)
    (f : Ω → ℂ) (K : ℕ) (lam : ℝ) (m : ℕ) :
    IsFinStoppingTime P K (fun ω => greedyStop K lam (fun n => finCondAvg (P n) f ω) m) := by
  classical
  let τ : ℕ → Ω → ℕ := fun k ω => greedyStop K lam (fun n => finCondAvg (P n) f ω) k
  change IsFinStoppingTime P K (τ m)
  induction m with
  | zero => exact ⟨fun _ => Nat.zero_le K, fun _ _ _ _ => Iff.rfl⟩
  | succ m ih =>
    refine ⟨fun ω => greedyStop_le K lam _ (m + 1), fun n ω ω' h => ?_⟩
    have hdir : ∀ ω₁ ω₂, ω₂ ∈ P n ω₁ → τ (m + 1) ω₁ ≤ n → τ (m + 1) ω₂ ≤ n := by
      intro ω₁ ω₂ h12 hle1
      have hτm_le1 : τ m ω₁ ≤ n := (greedyStop_le_succ K lam _ m).trans hle1
      have hτm_eq : τ m ω₂ = τ m ω₁ :=
        (ih.eq_iff href (τ m ω₁) (filtration_subset_of_le href hτm_le1 ω₁ h12)).mpr rfl
      dsimp only [τ, greedyStop] at hle1 ⊢
      split_ifs at hle1 with h1
      · have hspec := @Nat.find_spec _ (fun _ => Classical.dec _) h1
        have hτm_eq' : greedyStop K lam (fun n => finCondAvg (P n) f ω₂) m =
            greedyStop K lam (fun n => finCondAvg (P n) f ω₁) m := hτm_eq
        have hw : greedyStop K lam (fun n => finCondAvg (P n) f ω₂) m <
            @Nat.find _ (fun _ => Classical.dec _) h1 ∧
            @Nat.find _ (fun _ => Classical.dec _) h1 ≤ K ∧
            lam < ‖finCondAvg (P (@Nat.find _ (fun _ => Classical.dec _) h1)) f ω₂ -
              finCondAvg (P (greedyStop K lam (fun n => finCondAvg (P n) f ω₂) m)) f ω₂‖ := by
          refine ⟨hτm_eq'.symm ▸ hspec.1, hspec.2.1, ?_⟩
          rw [hτm_eq',
            isFinConstOn_finCondAvg (hP (@Nat.find _ (fun _ => Classical.dec _) h1)) f ω₁ ω₂
              (filtration_subset_of_le href hle1 ω₁ h12),
            isFinConstOn_finCondAvg
              (hP (greedyStop K lam (fun n => finCondAvg (P n) f ω₁) m)) f ω₁ ω₂
              (filtration_subset_of_le href hτm_le1 ω₁ h12)]
          exact hspec.2.2
        split_ifs with h2'
        · exact (@Nat.find_min' _ (fun _ => Classical.dec _) h2' _ hw).trans hle1
        · exact (h2' ⟨@Nat.find _ (fun _ => Classical.dec _) h1, hw⟩).elim
      · split_ifs with h2
        · exact (@Nat.find_spec _ (fun _ => Classical.dec _) h2).2.1.trans hle1
        · exact hle1
    exact ⟨hdir ω' ω ((hP n).mem_symm h), hdir ω ω' h⟩

/-- **Finite-space martingale $\lambda$-jump inequality** for $2 \le p < \infty$. -/
public theorem finite_martingale_jump_rpow_le {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {P : ℕ → Ω → Finset Ω} (hP : ∀ n, IsFinPartition (P n))
    (href : ∀ n ω, P (n + 1) ω ⊆ P n ω) (f : Ω → ℂ) (K : ℕ)
    {p : ℝ} (hp : 2 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    ∑ ω : Ω, (ENNReal.ofReal lam *
        ((jumpCountingFunction (Iic K) lam (fun n => finCondAvg (P n) f ω)).toENNReal) ^
          (1 / 2 : ℝ)) ^ p ≤
      ENNReal.ofReal ((2 * p * (1 + 2 * (p / (p - 1)))) ^ p) *
        ∑ ω : Ω, ENNReal.ofReal (‖finCondAvg (P K) f ω‖ ^ p) := by
  classical
  have hp0 : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  let lam' : ℝ := lam / 2
  have hlam' : 0 < lam' := half_pos hlam
  let τ : ℕ → Ω → ℕ := fun m ω => greedyStop K lam' (fun n => finCondAvg (P n) f ω) m
  have hτ_st : ∀ m, IsFinStoppingTime P K (τ m) := isFinStoppingTime_greedy hP href f K lam'
  have hτ_le_succ : ∀ m ω, τ m ω ≤ τ (m + 1) ω := fun m ω => greedyStop_le_succ K lam' _ m
  have hτK : ∀ ω, τ K ω = K := fun ω => greedyStop_eq_K K lam' _
  let A : ℕ → Ω → ℝ := fun k ω =>
    ∑ m ∈ Finset.range k, ‖finCondAvg (P (τ (m + 1) ω)) f ω - finCondAvg (P (τ m ω)) f ω‖ ^ 2
  have hAK_nn : ∀ ω, 0 ≤ A K ω := fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdom : ∀ ω : Ω,
      ENNReal.ofReal lam *
          ((jumpCountingFunction (Iic K) lam (fun n => finCondAvg (P n) f ω)).toENNReal) ^
            (1 / 2 : ℝ) ≤
        ENNReal.ofReal (2 * (A K ω) ^ (1 / 2 : ℝ)) := by
    intro ω
    have hgreed := jumpCounting_Iic_le_greedy K hlam' (fun n => finCondAvg (P n) f ω)
    rw [show 2 * lam' = lam by dsimp [lam']; ring] at hgreed
    calc ENNReal.ofReal lam *
            ((jumpCountingFunction (Iic K) lam (fun n => finCondAvg (P n) f ω)).toENNReal) ^
              (1 / 2 : ℝ)
        ≤ ENNReal.ofReal lam * (ENNReal.ofReal ((lam' ^ 2)⁻¹ * A K ω)) ^ (1 / 2 : ℝ) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow hgreed (by norm_num)) _
      _ = ENNReal.ofReal (lam * ((lam' ^ 2)⁻¹ * A K ω) ^ (1 / 2 : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hAK_nn ω))
            (by norm_num), ← ENNReal.ofReal_mul hlam.le]
      _ = ENNReal.ofReal (2 * (A K ω) ^ (1 / 2 : ℝ)) := by
          congr 1
          rw [Real.mul_rpow (inv_nonneg.mpr (sq_nonneg _)) (hAK_nn ω),
            Real.inv_rpow (sq_nonneg _), ← Real.rpow_two, ← Real.rpow_mul hlam'.le]
          norm_num; rw [← mul_assoc]; congr 1; dsimp [lam']; field_simp [hlam.ne']
  have hcond_Ak : ∀ (k : ℕ) (hk : k ≤ K) (H : Ω → ℝ), (∀ ω, 0 ≤ H ω) →
      (∀ n, IsFinConstOn (P n) (fun ω => if τ k ω = n then H ω else 0)) →
      ∑ ω : Ω, H ω * (A K ω - A k ω) ≤ ∑ ω : Ω, H ω * ‖finCondAvg (P K) f ω‖ ^ 2 := by
    intro k hk H hH0 hHconst
    have hdecomp : ∀ ω : Ω, H ω =
        ∑ n ∈ Finset.range (K + 1), if τ k ω = n then H ω else 0 := fun ω => by
      symm
      rw [Finset.sum_ite_eq (Finset.range (K + 1)) (τ k ω) (fun _ => H ω)]
      simp [Finset.mem_range.mpr (Nat.lt_succ_of_le ((hτ_st k).1 ω))]
    calc ∑ ω : Ω, H ω * (A K ω - A k ω)
        = ∑ n ∈ Finset.range (K + 1), ∑ ω : Ω,
            (if τ k ω = n then H ω else 0) * (A K ω - A k ω) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ω _ => by rw [← Finset.sum_mul, ← hdecomp ω]
      _ ≤ ∑ n ∈ Finset.range (K + 1), ∑ ω : Ω,
            (if τ k ω = n then H ω else 0) * ‖finCondAvg (P K) f ω‖ ^ 2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          let w : Ω → ℝ := fun ω => if τ k ω = n then H ω else 0
          have hAsplit : ∀ ω : Ω, A K ω - A k ω =
              ∑ m ∈ Finset.Ico k K,
                ‖finCondAvg (P (τ (m + 1) ω)) f ω - finCondAvg (P (τ m ω)) f ω‖ ^ 2 := fun ω => by
            dsimp [A]; rw [← Finset.sum_range_add_sum_Ico _ hk, add_sub_cancel_left]
          simp_rw [hAsplit, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hterm : ∀ m ∈ Finset.Ico k K,
              ∑ ω : Ω, w ω * ‖finCondAvg (P (τ (m + 1) ω)) f ω - finCondAvg (P (τ m ω)) f ω‖ ^ 2 =
                ∑ ω : Ω, w ω * (‖finCondAvg (P (τ (m + 1) ω)) f ω‖ ^ 2 -
                  ‖finCondAvg (P (τ m ω)) f ω‖ ^ 2) := fun m hm =>
            sum_weighted_stopped_norm_sub_sq hP href f (hτ_st m) (hτ_st (m + 1))
              (hτ_le_succ m) (hHconst n) fun ω hlt => by
                have hmono := monotone_nat_of_le_succ (fun r => hτ_le_succ r ω)
                  (Finset.mem_Ico.mp hm).1
                have hne : τ k ω ≠ n := by omega
                simp [w, hne]
          rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [← Finset.mul_sum,
            Finset.sum_Ico_sub (fun m => ‖finCondAvg (P (τ m ω)) f ω‖ ^ 2) hk, hτK ω]
          have hw0 : 0 ≤ w ω := by dsimp [w]; split_ifs; exacts [hH0 ω, le_rfl]
          exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hw0
      _ = ∑ ω : Ω, H ω * ‖finCondAvg (P K) f ω‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ω _ => by rw [← Finset.sum_mul, ← hdecomp ω]
  have hAK_bound : ∑ ω : Ω, A K ω ^ (p / 2) ≤
      (p * (1 + 2 * (p / (p - 1)))) ^ p * ∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p := by
    rcases eq_or_lt_of_le hp with rfl | hp2
    · have h0 := hcond_Ak 0 (Nat.zero_le K) (fun _ => 1) (fun _ => zero_le_one) fun n ω ω' h => by
        dsimp only
        have hiff := (hτ_st 0).eq_iff href n h
        by_cases h0 : τ 0 ω = n
        · simp [h0, hiff.mpr h0]
        · simp [h0, hiff.not.mpr h0]
      have hA0 : ∀ ω, A 0 ω = 0 := fun ω => by simp [A]
      simp only [hA0, sub_zero, one_mul, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
        Real.rpow_two] at h0 ⊢
      have hge1 : (1 : ℝ) ≤ (2 * (1 + 2 * ((2 : ℝ) / (2 - 1)))) ^ (2 : ℕ) := by norm_num
      exact h0.trans (by
        calc ∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ 2 = 1 * ∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ 2 :=
              (one_mul _).symm
          _ ≤ (2 * (1 + 2 * ((2 : ℝ) / (2 - 1)))) ^ (2 : ℕ) *
                ∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hge1 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · have hA_const : ∀ k n, IsFinConstOn (P n) (fun ω => if τ k ω = n then A k ω else 0) := by
        intro k n ω ω' h
        dsimp only
        have hτk := (hτ_st k).eq_iff href n h
        by_cases hkn : τ k ω = n
        · have hkn' : τ k ω' = n := hτk.mpr hkn
          simp only [hkn, hkn', ↓reduceIte]
          dsimp only [A]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmk : m + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
          have hτm1_le : τ (m + 1) ω ≤ n :=
            (monotone_nat_of_le_succ (fun r => hτ_le_succ r ω) hmk).trans hkn.le
          have hτm_le : τ m ω ≤ n := (hτ_le_succ m ω).trans hτm1_le
          have hτm1_eq : τ (m + 1) ω' = τ (m + 1) ω :=
            ((hτ_st (m + 1)).eq_iff href _ (filtration_subset_of_le href hτm1_le ω h)).mpr rfl
          have hτm_eq : τ m ω' = τ m ω :=
            ((hτ_st m).eq_iff href _ (filtration_subset_of_le href hτm_le ω h)).mpr rfl
          rw [hτm1_eq, hτm_eq,
            isFinConstOn_finCondAvg (hP (τ (m + 1) ω)) f ω ω'
              (filtration_subset_of_le href hτm1_le ω h),
            isFinConstOn_finCondAvg (hP (τ m ω)) f ω ω'
              (filtration_subset_of_le href hτm_le ω h)]
        · have hkn' : τ k ω' ≠ n := hτk.not.mpr hkn
          simp only [hkn, hkn', ↓reduceIte]
      let M : Ω → ℝ := fun ω =>
        Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
          (fun n => ‖finCondAvg (P n) f ω‖)
      have hgn := garsia_neveu_finite (q := p / 2) (by linarith) A
        (fun ω => 1 * ‖finCondAvg (P K) f ω‖ ^ 2) (fun ω => (2 * M ω) ^ 2)
        (fun ω => by simp [A])
        (fun k _ ω => by
          dsimp only [A]; rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (sq_nonneg _))
        (fun k _ ω => by
          dsimp only [A]
          rw [Finset.sum_range_succ, add_sub_cancel_left]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          calc ‖finCondAvg (P (τ (k + 1) ω)) f ω - finCondAvg (P (τ k ω)) f ω‖
              ≤ ‖finCondAvg (P (τ (k + 1) ω)) f ω‖ + ‖finCondAvg (P (τ k ω)) f ω‖ := norm_sub_le _ _
            _ ≤ M ω + M ω := add_le_add
                (Finset.le_sup' (f := fun n => ‖finCondAvg (P n) f ω‖)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le ((hτ_st (k + 1)).1 ω))))
                (Finset.le_sup' (f := fun n => ‖finCondAvg (P n) f ω‖)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le ((hτ_st k).1 ω))))
            _ = 2 * M ω := by ring)
        (fun _ => by positivity) (fun _ => sq_nonneg _)
        (fun k hk => by
          simp only [one_mul]
          refine hcond_Ak (k + 1) hk (fun ω => A (k + 1) ω ^ (p / 2 - 1) - A k ω ^ (p / 2 - 1))
            (fun ω => sub_nonneg.mpr (Real.rpow_le_rpow
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (by
                dsimp only [A]
                rw [Finset.sum_range_succ]
                exact le_add_of_nonneg_right (sq_nonneg _))
              (by linarith)))
            fun n ω ω' h => ?_
          dsimp only
          have hτ1 := (hτ_st (k + 1)).eq_iff href n h
          by_cases hkn : τ (k + 1) ω = n
          · have hkn' : τ (k + 1) ω' = n := hτ1.mpr hkn
            simp only [hkn, hkn', ↓reduceIte]
            have hA1 : A (k + 1) ω' = A (k + 1) ω := by
              have := hA_const (k + 1) n ω ω' h
              simpa only [hkn, hkn', ↓reduceIte] using this
            have hτk_le : τ k ω ≤ n := (hτ_le_succ k ω).trans hkn.le
            have hτk_eq : τ k ω' = τ k ω :=
              ((hτ_st k).eq_iff href _ (filtration_subset_of_le href hτk_le ω h)).mpr rfl
            have hA0' : A k ω' = A k ω := by
              have := hA_const k (τ k ω) ω ω' (filtration_subset_of_le href hτk_le ω h)
              simpa only [hτk_eq, ↓reduceIte] using this
            rw [hA1, hA0']
          · have hkn' : τ (k + 1) ω' ≠ n := hτ1.not.mpr hkn
            simp only [hkn, hkn', ↓reduceIte])
      have hres := garsia_neveu_doob_combine hP href f K hp2 le_rfl hAK_nn hgn
      simpa only [one_mul] using hres
  have hC_nn : 0 ≤ p * (1 + 2 * (p / (p - 1))) := by positivity
  calc ∑ ω : Ω, (ENNReal.ofReal lam *
          ((jumpCountingFunction (Iic K) lam (fun n => finCondAvg (P n) f ω)).toENNReal) ^
            (1 / 2 : ℝ)) ^ p
      ≤ ∑ ω : Ω, ENNReal.ofReal (2 * (A K ω) ^ (1 / 2 : ℝ)) ^ p :=
        Finset.sum_le_sum fun ω _ => ENNReal.rpow_le_rpow (hdom ω) hp0.le
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * ∑ ω : Ω, A K ω ^ (p / 2)) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun ω _ =>
          mul_nonneg (by positivity) (Real.rpow_nonneg (hAK_nn ω) _)]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (hAK_nn ω) _))
          hp0.le, Real.mul_rpow zero_le_two (Real.rpow_nonneg (hAK_nn ω) _),
          ← Real.rpow_mul (hAK_nn ω), one_div_mul_eq_div]
    _ ≤ ENNReal.ofReal ((2 * p * (1 + 2 * (p / (p - 1)))) ^ p *
          ∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (2 : ℝ) ^ p * ∑ ω : Ω, A K ω ^ (p / 2)
            ≤ (2 : ℝ) ^ p * ((p * (1 + 2 * (p / (p - 1)))) ^ p *
                ∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p) :=
              mul_le_mul_of_nonneg_left hAK_bound (by positivity)
          _ = (2 * p * (1 + 2 * (p / (p - 1)))) ^ p * ∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p := by
              rw [← mul_assoc, ← Real.mul_rpow zero_le_two hC_nn]; ring_nf
    _ = ENNReal.ofReal ((2 * p * (1 + 2 * (p / (p - 1)))) ^ p) *
          ∑ ω : Ω, ENNReal.ofReal (‖finCondAvg (P K) f ω‖ ^ p) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _]

/-- **Finite-space martingale oscillation inequality** for $2 \le p < \infty$. -/
public theorem finite_martingale_osc_forward_rpow_le {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {P : ℕ → Ω → Finset Ω} (hP : ∀ n, IsFinPartition (P n))
    (href : ∀ n ω, P (n + 1) ω ⊆ P n ω) (f : Ω → ℂ) (K J : ℕ)
    (t : Fin (J + 1) → ℕ) (ht : StrictMono t) (htK : t (Fin.last J) ≤ K)
    {p : ℝ} (hp : 2 ≤ p) :
    let oscSq : Ω → ℝ := fun ω =>
      ∑ j : Fin J, (Finset.sup' (Finset.Icc (t j.castSucc) (t j.succ))
        (Finset.nonempty_Icc.mpr (ht Fin.castSucc_lt_succ).le)
        (fun n => ‖finCondAvg (P n) f ω - finCondAvg (P (t j.castSucc)) f ω‖)) ^ 2
    ∑ ω : Ω, oscSq ω ^ (p / 2) ≤
      (4 * p * (1 + 2 * (p / (p - 1)))) ^ p * ∑ ω : Ω, ‖finCondAvg (P K) f ω‖ ^ p := by
  classical
  intro oscSq
  let term : Fin J → Ω → ℝ := fun j ω =>
    (Finset.sup' (Finset.Icc (t j.castSucc) (t j.succ))
      (Finset.nonempty_Icc.mpr (ht Fin.castSucc_lt_succ).le)
      (fun n => ‖finCondAvg (P n) f ω - finCondAvg (P (t j.castSucc)) f ω‖)) ^ 2
  let A : ℕ → Ω → ℝ := fun r ω => ∑ j : Fin J, if j.1 < r then term j ω else 0
  have hAJ : ∀ ω, A J ω = oscSq ω := fun ω => by
    dsimp only [A, oscSq, term]; simp only [Fin.is_lt, ↓reduceIte]
  have hA0 : ∀ ω, A 0 ω = 0 := fun ω => by simp [A]
  have hAmono : ∀ r < J, ∀ ω, A r ω ≤ A (r + 1) ω := fun r _ ω =>
    Finset.sum_le_sum fun j _ => by
      by_cases h1 : j.1 < r
      · simp [h1, Nat.lt_succ_of_lt h1]
      · simp only [h1, ↓reduceIte]; split_ifs; exacts [sq_nonneg _, le_rfl]
  have hAstep : ∀ (r : ℕ) (hr : r < J) (ω : Ω), A (r + 1) ω - A r ω = term ⟨r, hr⟩ ω :=
    fun r hr ω => by
      dsimp only [A]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨r, hr⟩]
      · simp
      · intro j _ hne
        have hne' : j.1 ≠ r := fun h => hne (Fin.ext h)
        by_cases h1 : j.1 < r
        · simp [h1, Nat.lt_succ_of_lt h1]
        · have h2 : ¬ j.1 < r + 1 := by omega
          simp [h1, h2]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hblock : ∀ (j : Fin J) (H : Ω → ℝ), (∀ ω, 0 ≤ H ω) → IsFinConstOn (P (t j.castSucc)) H →
      ∑ ω : Ω, H ω * term j ω ≤
        4 * ∑ ω : Ω, H ω * (‖finCondAvg (P (t j.succ)) f ω‖ ^ 2 -
          ‖finCondAvg (P (t j.castSucc)) f ω‖ ^ 2) := by
    intro j H hH0 hHconst
    let a := t j.castSucc
    let b := t j.succ
    have hab : a ≤ b := (ht Fin.castSucc_lt_succ).le
    let L := b - a
    let P' : ℕ → Ω → Finset Ω := fun m => P (a + m)
    have hP' : ∀ m, IsFinPartition (P' m) := fun m => hP (a + m)
    have href' : ∀ m ω, P' (m + 1) ω ⊆ P' m ω := fun m ω => by
      simpa only [P', Nat.add_assoc] using href (a + m) ω
    let g : Ω → ℂ := fun ω =>
      ((Real.sqrt (H ω) : ℝ) : ℂ) * (finCondAvg (P b) f ω - finCondAvg (P a) f ω)
    have hcond_g : ∀ m ≤ L, finCondAvg (P' m) g = fun ω =>
        ((Real.sqrt (H ω) : ℝ) : ℂ) * (finCondAvg (P (a + m)) f ω - finCondAvg (P a) f ω) := by
      intro m hm; ext ω
      have hH_const_m : IsFinConstOn (P' m) (fun ω' => ((Real.sqrt (H ω') : ℝ) : ℂ)) :=
        fun ω₁ ω₂ h => by
          dsimp only; rw [hHconst ω₁ ω₂ (filtration_subset_of_le href (Nat.le_add_right a m) ω₁ h)]
      have hFa_const_m : IsFinConstOn (P' m) (finCondAvg (P a) f) :=
        isFinConstOn_of_subset (filtration_subset_of_le href (Nat.le_add_right a m))
          (isFinConstOn_finCondAvg (hP a) f)
      have hpull : ∀ (c : Ω → ℂ), IsFinConstOn (P' m) c → ∀ (u : Ω → ℂ),
          finCondAvg (P' m) (fun ω' => c ω' * u ω') ω = c ω * finCondAvg (P' m) u ω := by
        intro c hc u
        simp only [finCondAvg]
        have hsum : ∑ ω' ∈ P' m ω, c ω' * u ω' = c ω * ∑ ω' ∈ P' m ω, u ω' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω' hω' => by rw [hc ω ω' hω']
        rw [hsum]; ring
      dsimp only [g]
      rw [hpull _ hH_const_m]
      congr 1
      have hsub : finCondAvg (P' m) (fun ω' => finCondAvg (P b) f ω' - finCondAvg (P a) f ω') ω =
          finCondAvg (P' m) (finCondAvg (P b) f) ω - finCondAvg (P' m) (finCondAvg (P a) f) ω := by
        simp only [finCondAvg, Finset.sum_sub_distrib, mul_sub]
      rw [hsub, finCondAvg_finCondAvg (hP' m) (hP b)
        (filtration_subset_of_le href (by omega : a + m ≤ b)) f,
        finCondAvg_eq_self_of_isFinConstOn (hP' m) hFa_const_m]
    have hdoob2 := finite_doob_maximal_rpow_le hP' href' g L (p := 2) (by norm_num)
    rw [show ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 by norm_num] at hdoob2
    have hlhs : ∑ ω : Ω, H ω * term j ω ≤
        ∑ ω : Ω, (Finset.sup' (Finset.range (L + 1)) Finset.nonempty_range_add_one
          (fun m => ‖finCondAvg (P' m) g ω‖)) ^ (2 : ℝ) := by
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [Real.rpow_two]
      obtain ⟨n, hnIcc, hneq⟩ := Finset.exists_mem_eq_sup'
        (Finset.nonempty_Icc.mpr hab) (fun n => ‖finCondAvg (P n) f ω - finCondAvg (P a) f ω‖)
      have hna := (Finset.mem_Icc.mp hnIcc).1
      have hnb := (Finset.mem_Icc.mp hnIcc).2
      let m := n - a
      have hmL : m ≤ L := by omega
      have ham : a + m = n := by omega
      have hval : ‖finCondAvg (P' m) g ω‖ =
          Real.sqrt (H ω) * ‖finCondAvg (P n) f ω - finCondAvg (P a) f ω‖ := by
        rw [hcond_g m hmL, ham, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hle_sup : Real.sqrt (H ω) * ‖finCondAvg (P n) f ω - finCondAvg (P a) f ω‖ ≤
          Finset.sup' (Finset.range (L + 1)) Finset.nonempty_range_add_one
            (fun r => ‖finCondAvg (P' r) g ω‖) := by
        rw [← hval]
        exact Finset.le_sup' (f := fun r => ‖finCondAvg (P' r) g ω‖)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hmL))
      change H ω * ((Finset.Icc a b).sup' (Finset.nonempty_Icc.mpr hab)
          (fun r => ‖finCondAvg (P r) f ω - finCondAvg (P a) f ω‖)) ^ 2 ≤ _
      rw [hneq]
      calc H ω * ‖finCondAvg (P n) f ω - finCondAvg (P a) f ω‖ ^ 2
          = (Real.sqrt (H ω) * ‖finCondAvg (P n) f ω - finCondAvg (P a) f ω‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (hH0 ω)]
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hle_sup 2
    have hrhs : ∑ ω : Ω, ‖finCondAvg (P' L) g ω‖ ^ (2 : ℝ) =
        ∑ ω : Ω, H ω * (‖finCondAvg (P b) f ω‖ ^ 2 - ‖finCondAvg (P a) f ω‖ ^ 2) := by
      have haL : a + L = b := by omega
      have hEq : ∑ ω : Ω, ‖finCondAvg (P' L) g ω‖ ^ (2 : ℝ) =
          ∑ ω : Ω, H ω * ‖finCondAvg (P b) f ω - finCondAvg (P a) f ω‖ ^ 2 :=
        Finset.sum_congr rfl fun ω _ => by
          rw [Real.rpow_two, hcond_g L le_rfl, haL, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hH0 ω)]
      rw [hEq]
      exact sum_weighted_norm_sub_sq hP href f hab hHconst
    linarith
  have hcond_Ar : ∀ (r : ℕ) (hr : r ≤ J) (H : Ω → ℝ),
      (∀ ω, 0 ≤ H ω) → IsFinConstOn (P (t ⟨r, Nat.lt_succ_of_le hr⟩)) H →
      ∑ ω : Ω, H ω * (A J ω - A r ω) ≤ 4 * ∑ ω : Ω, H ω * ‖finCondAvg (P K) f ω‖ ^ 2 := by
    intro r hr H hH0 hHconst
    have hAdiff : ∀ ω : Ω, A J ω - A r ω =
        ∑ j : Fin J, if r ≤ j.1 then term j ω else 0 := fun ω => by
      dsimp only [A]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : j.1 < r
      · have h2 : ¬ r ≤ j.1 := by omega
        simp [j.2, h1, h2]
      · have h2 : r ≤ j.1 := by omega
        simp [j.2, h1, h2]
    simp_rw [hAdiff, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum_le : ∑ j : Fin J, ∑ ω : Ω, H ω * (if r ≤ j.1 then term j ω else 0) ≤
        ∑ j : Fin J, if r ≤ j.1 then
          4 * ∑ ω : Ω, H ω * (‖finCondAvg (P (t j.succ)) f ω‖ ^ 2 -
            ‖finCondAvg (P (t j.castSucc)) f ω‖ ^ 2) else 0 := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h1 : r ≤ j.1
      · simp only [h1, ↓reduceIte]
        exact hblock j H hH0 (isFinConstOn_of_subset
          (filtration_subset_of_le href (ht.monotone (Fin.mk_le_mk.mpr h1))) hHconst)
      · simp [h1]
    refine hsum_le.trans ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have htele : ∑ j ∈ Finset.univ.filter (fun j : Fin J => r ≤ j.1),
        ∑ ω : Ω, H ω * (‖finCondAvg (P (t j.succ)) f ω‖ ^ 2 -
          ‖finCondAvg (P (t j.castSucc)) f ω‖ ^ 2) =
        ∑ ω : Ω, H ω * (‖finCondAvg (P (t (Fin.last J))) f ω‖ ^ 2 -
          ‖finCondAvg (P (t ⟨r, Nat.lt_succ_of_le hr⟩)) f ω‖ ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← Finset.mul_sum]; congr 1
      let u : ℕ → ℝ := fun m =>
        if h : m ≤ J then ‖finCondAvg (P (t ⟨m, Nat.lt_succ_of_le h⟩)) f ω‖ ^ 2 else 0
      have hreidx : ∑ j ∈ Finset.univ.filter (fun j : Fin J => r ≤ j.1),
          (‖finCondAvg (P (t j.succ)) f ω‖ ^ 2 - ‖finCondAvg (P (t j.castSucc)) f ω‖ ^ 2) =
          ∑ m ∈ Finset.Ico r J, (u (m + 1) - u m) := by
        refine Finset.sum_nbij (fun j => j.1)
          (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
          (fun j _ => by
            simp only [u, Nat.succ_le_of_lt j.2, j.2.le, ↓reduceDIte]; rfl)
      rw [hreidx, Finset.sum_Ico_sub u hr]
      simp only [u, le_rfl, hr, ↓reduceDIte, Fin.last]
    rw [htele, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 4)
    have hFK : ∑ ω : Ω, H ω * ‖finCondAvg (P (t (Fin.last J))) f ω‖ ^ 2 ≤
        ∑ ω : Ω, H ω * ‖finCondAvg (P K) f ω‖ ^ 2 := by
      have horth := sum_weighted_norm_sub_sq hP href f htK
        (isFinConstOn_of_subset
          (filtration_subset_of_le href (ht.monotone (Fin.mk_le_mk.mpr hr))) hHconst)
      have hnn : 0 ≤ ∑ ω : Ω, H ω * ‖finCondAvg (P K) f ω -
          finCondAvg (P (t (Fin.last J))) f ω‖ ^ 2 :=
        Finset.sum_nonneg fun ω _ => mul_nonneg (hH0 ω) (sq_nonneg _)
      simp_rw [mul_sub, Finset.sum_sub_distrib] at horth; linarith
    exact (Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (hH0 ω)).trans hFK
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have h0 := hcond_Ar 0 (Nat.zero_le J) (fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ => rfl)
    simp only [hAJ, hA0, sub_zero, one_mul, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
      Real.rpow_two] at h0 ⊢
    have hge4 : (4 : ℝ) ≤ (4 * 2 * (1 + 2 * ((2 : ℝ) / (2 - 1)))) ^ (2 : ℕ) := by norm_num
    exact h0.trans (mul_le_mul_of_nonneg_right hge4 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have hA_const : ∀ (r : ℕ) (hr : r ≤ J),
        IsFinConstOn (P (t ⟨r, Nat.lt_succ_of_le hr⟩)) (A r) := fun r hr ω ω' h => by
      dsimp only [A]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : j.1 < r
      · simp only [h1, ↓reduceIte, term]
        congr 1
        refine Finset.sup'_congr _ rfl fun n hn => ?_
        have hnb := (Finset.mem_Icc.mp hn).2
        have hle_r : t j.succ ≤ t ⟨r, Nat.lt_succ_of_le hr⟩ :=
          ht.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt h1))
        have ha_le : t j.castSucc ≤ t ⟨r, Nat.lt_succ_of_le hr⟩ :=
          (ht Fin.castSucc_lt_succ).le.trans hle_r
        rw [isFinConstOn_finCondAvg (hP n) f ω ω'
              (filtration_subset_of_le href (hnb.trans hle_r) ω h),
            isFinConstOn_finCondAvg (hP (t j.castSucc)) f ω ω'
              (filtration_subset_of_le href ha_le ω h)]
      · simp [h1]
    let M : Ω → ℝ := fun ω =>
      Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one
        (fun n => ‖finCondAvg (P n) f ω‖)
    have hgn := garsia_neveu_finite (q := p / 2) (by linarith) A
      (fun ω => 4 * ‖finCondAvg (P K) f ω‖ ^ 2) (fun ω => (2 * M ω) ^ 2) hA0 hAmono
      (fun r hr ω => by
        rw [hAstep r hr ω]
        dsimp only [term]
        refine pow_le_pow_left₀ ((norm_nonneg _).trans (Finset.le_sup'
          (f := fun n => ‖finCondAvg (P n) f ω -
            finCondAvg (P (t (⟨r, hr⟩ : Fin J).castSucc)) f ω‖)
          (Finset.left_mem_Icc.mpr (ht Fin.castSucc_lt_succ).le))) ?_ 2
        refine Finset.sup'_le _ _ fun n hn => ?_
        have hnK : n ≤ K := ((Finset.mem_Icc.mp hn).2).trans
          ((ht.monotone (Fin.le_last _)).trans htK)
        have haK : t (⟨r, hr⟩ : Fin J).castSucc ≤ K := (ht.monotone (Fin.le_last _)).trans htK
        calc ‖finCondAvg (P n) f ω - finCondAvg (P (t (⟨r, hr⟩ : Fin J).castSucc)) f ω‖
            ≤ ‖finCondAvg (P n) f ω‖ + ‖finCondAvg (P (t (⟨r, hr⟩ : Fin J).castSucc)) f ω‖ :=
              norm_sub_le _ _
          _ ≤ M ω + M ω := add_le_add
              (Finset.le_sup' (f := fun m => ‖finCondAvg (P m) f ω‖)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hnK)))
              (Finset.le_sup' (f := fun m => ‖finCondAvg (P m) f ω‖)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le haK)))
          _ = 2 * M ω := by ring)
      (fun _ => by positivity) (fun _ => sq_nonneg _)
      (fun r hr => by
        have hH0 : ∀ ω, 0 ≤ A (r + 1) ω ^ (p / 2 - 1) - A r ω ^ (p / 2 - 1) := fun ω =>
          sub_nonneg.mpr (Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ => by split_ifs; exacts [sq_nonneg _, le_rfl])
            (hAmono r hr ω) (by linarith))
        have hHc : IsFinConstOn (P (t ⟨r + 1, Nat.lt_succ_of_le hr⟩))
            (fun ω => A (r + 1) ω ^ (p / 2 - 1) - A r ω ^ (p / 2 - 1)) := fun ω ω' h => by
          dsimp only
          rw [hA_const (r + 1) hr ω ω' h,
            hA_const r hr.le ω ω' (filtration_subset_of_le href
              (ht.monotone (Fin.mk_le_mk.mpr (Nat.le_succ r))) ω h)]
        refine (hcond_Ar (r + 1) hr _ hH0 hHc).trans_eq ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)
    have hosc0 : ∀ ω, 0 ≤ oscSq ω := fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _
    simpa only [hAJ] using garsia_neveu_doob_combine hP href f K hp2 (by norm_num : (1 : ℝ) ≤ 4)
      (fun ω => hAJ ω ▸ hosc0 ω) hgn

end FiniteJumpAndOscillation

end MeasureTheory.ContinuousPolyVar
