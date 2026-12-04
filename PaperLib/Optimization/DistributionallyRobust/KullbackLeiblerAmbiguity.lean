module

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete Kullback–Leibler Ambiguity Sets and Exponential Perspective Duality

Reusable distributionally robust optimization theory for discrete forward Kullback–Leibler (KL)
ambiguity sets on finite scenario spaces `κ` and the one-dimensional exponential perspective
function `(x, y) ↦ x * exp (y / x - 1)`:

1. **Discrete forward-KL ambiguity set**: `Optimization.discreteKLBall`,
   `Optimization.discreteKLBall_def`, `Optimization.mem_discreteKLBall_iff`,
   `Optimization.self_mem_discreteKLBall`, `Optimization.nonempty_discreteKLBall`,
   `Optimization.convex_discreteKLBall`, `Optimization.isCompact_discreteKLBall`,
   `Optimization.discreteKLBall_mono`, `Optimization.single_mem_discreteKLBall_iff`,
   `Optimization.discreteKLBall_unique`, and `Optimization.pushforward_mem_discreteKLBall`.
2. **Exponential perspective function & Hessian convexity**: `Optimization.expPerspective`,
   `Optimization.expPerspective_def`, `Optimization.expPerspective_of_pos`,
   `Optimization.expPerspective_zero`, `Optimization.expPerspective_of_nonpos`,
   `Optimization.expPerspective_nonneg`, `Optimization.expPerspective_eq_realPerspective`,
   `Optimization.strictMonoOn_expPerspective_right`,
   `Optimization.monotone_expPerspective_right`, `Optimization.convexOn_expPerspective`, and
   `Optimization.expPerspective_hessian_quadForm_nonneg`.
3. **KL-ball worst-case expectation duality**: `Optimization.klDualObj`,
   `Optimization.klDualObj_def`, `Optimization.klDualObj_of_pos`,
   `Optimization.sum_mul_le_klDualObj`, `Optimization.sum_mul_le_klDualObj_of_nonneg`,
   `Optimization.exists_klDualObj_eq_of_lt_maxRadius`,
   `Optimization.exists_klDualObj_closure_eq_of_pos`, and `Optimization.klDualObj_sInf_eq_sSup`.

## Main declarations

- `Optimization.discreteKLBall`, `Optimization.discreteKLBall_def`,
  `Optimization.mem_discreteKLBall_iff`, `Optimization.self_mem_discreteKLBall`,
  `Optimization.nonempty_discreteKLBall`, `Optimization.convex_discreteKLBall`,
  `Optimization.isCompact_discreteKLBall`, `Optimization.discreteKLBall_mono`,
  `Optimization.single_mem_discreteKLBall_iff`, `Optimization.discreteKLBall_unique`,
  `Optimization.pushforward_mem_discreteKLBall`.
- `Optimization.expPerspective`, `Optimization.expPerspective_def`,
  `Optimization.expPerspective_of_pos`, `Optimization.expPerspective_zero`,
  `Optimization.expPerspective_of_nonpos`, `Optimization.expPerspective_nonneg`,
  `Optimization.expPerspective_eq_realPerspective`,
  `Optimization.strictMonoOn_expPerspective_right`,
  `Optimization.monotone_expPerspective_right`, `Optimization.convexOn_expPerspective`,
  `Optimization.expPerspective_hessian_quadForm_nonneg`.
- `Optimization.klDualObj`, `Optimization.klDualObj_def`, `Optimization.klDualObj_of_pos`,
  `Optimization.sum_mul_le_klDualObj`, `Optimization.sum_mul_le_klDualObj_of_nonneg`,
  `Optimization.exists_klDualObj_eq_of_lt_maxRadius`,
  `Optimization.exists_klDualObj_closure_eq_of_pos`, `Optimization.klDualObj_sInf_eq_sSup`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Optimization

/-! ### 1. Discrete forward-KL ambiguity set -/

section DiscreteKLBall

/-- The discrete forward Kullback–Leibler ambiguity ball of radius `ρ` around `pBar : κ → ℝ`,
consisting of probability distributions `p : κ → ℝ` (`0 ≤ p k` and `∑ k, p k = 1`) with
`pBar k = 0 → p k = 0` and `InformationTheory.discreteKLDiv p pBar ≤ ρ`. -/
@[expose] def discreteKLBall {κ : Type*} [Fintype κ] (pBar : κ → ℝ) (ρ : ℝ) : Set (κ → ℝ) :=
  {p | ((∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1) ∧ (∀ k, pBar k = 0 → p k = 0) ∧
    InformationTheory.discreteKLDiv p pBar ≤ ρ}

/-- Definitional unfolding of `discreteKLBall`. -/
lemma discreteKLBall_def {κ : Type*} [Fintype κ] (pBar : κ → ℝ) (ρ : ℝ) :
    discreteKLBall pBar ρ =
      {p | ((∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1) ∧ (∀ k, pBar k = 0 → p k = 0) ∧
        InformationTheory.discreteKLDiv p pBar ≤ ρ} := rfl

/-- Membership characterization for `discreteKLBall`. -/
lemma mem_discreteKLBall_iff {κ : Type*} [Fintype κ] {p pBar : κ → ℝ} {ρ : ℝ} :
    p ∈ discreteKLBall pBar ρ ↔
      ((∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1) ∧ (∀ k, pBar k = 0 → p k = 0) ∧
        InformationTheory.discreteKLDiv p pBar ≤ ρ :=
  Iff.rfl

/-- The reference distribution `pBar` lies in `discreteKLBall pBar ρ` whenever `0 ≤ ρ`. -/
theorem self_mem_discreteKLBall {κ : Type*} [Fintype κ] {pBar : κ → ℝ}
    (hpBar : (∀ k, 0 ≤ pBar k) ∧ ∑ k, pBar k = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    pBar ∈ discreteKLBall pBar ρ := by
  refine ⟨hpBar, fun _ h ↦ h, ?_⟩
  rw [InformationTheory.discreteKLDiv_self]
  exact hρ

/-- `discreteKLBall pBar ρ` is nonempty whenever `pBar` lies in the probability simplex and
`0 ≤ ρ`. -/
theorem nonempty_discreteKLBall {κ : Type*} [Fintype κ] {pBar : κ → ℝ}
    (hpBar : (∀ k, 0 ≤ pBar k) ∧ ∑ k, pBar k = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (discreteKLBall pBar ρ).Nonempty :=
  ⟨pBar, self_mem_discreteKLBall hpBar hρ⟩

private lemma convex_simplex (κ : Type*) [Fintype κ] :
    Convex ℝ {p : κ → ℝ | (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1} := by
  refine fun p hp q hq a b ha hb hab ↦ ⟨fun k ↦ add_nonneg (mul_nonneg ha (hp.1 k))
    (mul_nonneg hb (hq.1 k)), ?_⟩
  simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2, mul_one, mul_one,
    hab]

private lemma isCompact_simplex (κ : Type*) [Fintype κ] :
    IsCompact {p : κ → ℝ | (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1} := by
  have hclosed : IsClosed {p : κ → ℝ | (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1} := by
    have heq : {p : κ → ℝ | (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1} =
        (⋂ k, {p : κ → ℝ | 0 ≤ p k}) ∩ {p : κ → ℝ | ∑ k, p k = 1} := by
      ext p; simp [Set.mem_iInter]
    rw [heq]
    refine (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter ?_
    have hsum : Continuous (fun p : κ → ℝ ↦ ∑ k, p k) := by
      classical
      refine Finset.induction_on Finset.univ continuous_const fun a s ha ih ↦ ?_
      simp_rw [Finset.sum_insert ha]
      exact (continuous_apply a).add ih
    exact isClosed_eq hsum continuous_const
  have hsub : {p : κ → ℝ | (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1} ⊆
      Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1) := by
    intro p hp k _
    exact ⟨hp.1 k, hp.2 ▸ Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ k)⟩
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed hsub

private lemma single_mem_simplex {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ) :
    Pi.single k₀ (1 : ℝ) ∈ {p : κ → ℝ | (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1} :=
  ⟨fun k ↦ by by_cases h : k = k₀ <;> simp [h], by simp⟩

private lemma convexOn_neg_log_Ioi : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun z ↦ -Real.log z) :=
  strictConcaveOn_log_Ioi.concaveOn.neg

private lemma mul_log_div_abs_eq {u b : ℝ} (hu : 0 ≤ u) :
    u * Real.log (u / b) = u * Real.log (u / |b|) := by
  rcases eq_or_lt_of_le hu with rfl | hu'
  · simp
  · congr 1
    rw [← Real.log_abs, abs_div, abs_of_pos hu']

private lemma mul_log_div_convex_combo {c u₁ u₂ a b : ℝ} (hc : 0 < c) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u₁ + b * u₂) * Real.log ((a * u₁ + b * u₂) / c) ≤
      a * (u₁ * Real.log (u₁ / c)) + b * (u₂ * Real.log (u₂ / c)) := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; simp [hab]
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp only [add_zero] at hab; simp [hab]
  rcases eq_or_lt_of_le hu₁ with rfl | hu₁'
  · rcases eq_or_lt_of_le hu₂ with rfl | hu₂'
    · simp
    · simp only [mul_zero, zero_add, zero_div, Real.log_zero]
      have hle : Real.log (b * u₂ / c) ≤ Real.log (u₂ / c) := by
        apply Real.log_le_log (by positivity)
        rw [mul_div_assoc]
        exact mul_le_of_le_one_left (div_nonneg hu₂'.le hc.le) (by linarith)
      calc (b * u₂) * Real.log (b * u₂ / c)
          ≤ (b * u₂) * Real.log (u₂ / c) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = b * (u₂ * Real.log (u₂ / c)) := by ring
  · rcases eq_or_lt_of_le hu₂ with rfl | hu₂'
    · simp only [mul_zero, add_zero, zero_div, Real.log_zero]
      have hle : Real.log (a * u₁ / c) ≤ Real.log (u₁ / c) := by
        apply Real.log_le_log (by positivity)
        rw [mul_div_assoc]
        exact mul_le_of_le_one_left (div_nonneg hu₁'.le hc.le) (by linarith)
      calc (a * u₁) * Real.log (a * u₁ / c)
          ≤ (a * u₁) * Real.log (u₁ / c) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = a * (u₁ * Real.log (u₁ / c)) := by ring
    · have hp₁ : (c, u₁) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Set.Ioi (0 : ℝ)} :=
        ⟨hu₁', by simp only [Set.mem_Ioi, smul_eq_mul]; positivity⟩
      have hp₂ : (c, u₂) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Set.Ioi (0 : ℝ)} :=
        ⟨hu₂', by simp only [Set.mem_Ioi, smul_eq_mul]; positivity⟩
      have hpersp := (TauCeti.convexOn_realPerspective convexOn_neg_log_Ioi).2 hp₁ hp₂ ha hb hab
      have hcomb : a • (c, u₁) + b • (c, u₂) = (c, a * u₁ + b * u₂) := by
        ext <;> simp [smul_eq_mul, ← add_mul, hab]
      rw [hcomb] at hpersp
      have hu12 : 0 < a * u₁ + b * u₂ := by positivity
      rw [TauCeti.realPerspective_of_pos _ hu12, TauCeti.realPerspective_of_pos _ hu₁',
        TauCeti.realPerspective_of_pos _ hu₂'] at hpersp
      simp only [smul_eq_mul, ← Real.log_inv, inv_mul_eq_div, inv_div] at hpersp
      simpa only [smul_eq_mul] using hpersp

/-- For any `pBar : κ → ℝ` and `ρ : ℝ`, `discreteKLBall pBar ρ` is convex. -/
theorem convex_discreteKLBall {κ : Type*} [Fintype κ] (pBar : κ → ℝ) (ρ : ℝ) :
    Convex ℝ (discreteKLBall pBar ρ) := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_simplex κ hp.1 hq.1 ha hb hab, fun k hk ↦ ?_, ?_⟩
  · simp [hp.2.1 k hk, hq.2.1 k hk]
  · rw [InformationTheory.discreteKLDiv_eq_sum]
    have hsum : ∑ k, (a * p k + b * q k) * Real.log ((a * p k + b * q k) / pBar k) ≤
        ∑ k, (a * (p k * Real.log (p k / pBar k)) + b * (q k * Real.log (q k / pBar k))) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hk0 : pBar k = 0
      · simp [hk0, hp.2.1 k hk0, hq.2.1 k hk0]
      · have hpk : 0 ≤ p k := hp.1.1 k
        have hqk : 0 ≤ q k := hq.1.1 k
        have hrk : 0 ≤ a * p k + b * q k := add_nonneg (mul_nonneg ha hpk) (mul_nonneg hb hqk)
        rw [mul_log_div_abs_eq hrk, mul_log_div_abs_eq hpk, mul_log_div_abs_eq hqk]
        exact mul_log_div_convex_combo (abs_pos.2 hk0) hpk hqk ha hb hab
    calc ∑ k, (a • p + b • q) k * Real.log ((a • p + b • q) k / pBar k)
        = ∑ k, (a * p k + b * q k) * Real.log ((a * p k + b * q k) / pBar k) := by
          simp [smul_eq_mul]
      _ ≤ ∑ k, (a * (p k * Real.log (p k / pBar k)) + b * (q k * Real.log (q k / pBar k))) := hsum
      _ = a * InformationTheory.discreteKLDiv p pBar +
            b * InformationTheory.discreteKLDiv q pBar := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← InformationTheory.discreteKLDiv_eq_sum, ← InformationTheory.discreteKLDiv_eq_sum]
      _ ≤ a * ρ + b * ρ := add_le_add (mul_le_mul_of_nonneg_left hp.2.2 ha)
            (mul_le_mul_of_nonneg_left hq.2.2 hb)
      _ = ρ := by rw [← add_mul, hab, one_mul]

private lemma continuous_mul_log_div (c : ℝ) : Continuous (fun u : ℝ ↦ u * Real.log (u / c)) := by
  by_cases hc : c = 0
  · subst hc; simp [continuous_const]
  · have heq : (fun u : ℝ ↦ u * Real.log (u / c)) =
        fun u : ℝ ↦ u * Real.log u - u * Real.log c := by
      ext u
      by_cases hu : u = 0
      · simp [hu]
      · rw [Real.log_div hu hc, mul_sub]
    rw [heq]
    exact Real.continuous_mul_log.sub (continuous_id.mul continuous_const)

/-- For any `pBar : κ → ℝ` and `ρ : ℝ`, `discreteKLBall pBar ρ` is compact. -/
theorem isCompact_discreteKLBall {κ : Type*} [Fintype κ] (pBar : κ → ℝ) (ρ : ℝ) :
    IsCompact (discreteKLBall pBar ρ) := by
  refine IsCompact.of_isClosed_subset (isCompact_simplex κ) ?_ (fun _ h ↦ h.1)
  have heq : discreteKLBall pBar ρ =
      {p : κ → ℝ | (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1} ∩
        (⋂ k, {p : κ → ℝ | pBar k = 0 → p k = 0}) ∩
        {p : κ → ℝ | InformationTheory.discreteKLDiv p pBar ≤ ρ} := by
    ext p
    simp only [discreteKLBall_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
  rw [heq]
  refine (((isCompact_simplex κ).isClosed).inter (isClosed_iInter fun k ↦ ?_)).inter ?_
  · by_cases hk : pBar k = 0
    · simp [hk, isClosed_eq (continuous_apply k) continuous_const]
    · simp [hk]
  · have hcont : Continuous (fun p : κ → ℝ ↦ InformationTheory.discreteKLDiv p pBar) := by
      classical
      simp_rw [InformationTheory.discreteKLDiv_eq_sum]
      refine Finset.induction_on Finset.univ continuous_const fun a s ha ih ↦ ?_
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_mul_log_div (pBar a)).comp (continuous_apply a)).add ih
    exact isClosed_le hcont continuous_const

/-- Monotonicity of `discreteKLBall` in the radius parameter `ρ`. -/
theorem discreteKLBall_mono {κ : Type*} [Fintype κ] (pBar : κ → ℝ) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    discreteKLBall pBar ρ₁ ⊆ discreteKLBall pBar ρ₂ :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans hρ⟩

/-- A Dirac point mass `Pi.single k₀ 1` lies in `discreteKLBall pBar ρ` if and only if
`0 < pBar k₀` and `-Real.log (pBar k₀) ≤ ρ`. -/
theorem single_mem_discreteKLBall_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {pBar : κ → ℝ} (hpBar : (∀ k, 0 ≤ pBar k) ∧ ∑ k, pBar k = 1) {ρ : ℝ} (_hρ : 0 ≤ ρ)
    (k₀ : κ) :
    Pi.single k₀ 1 ∈ discreteKLBall pBar ρ ↔ 0 < pBar k₀ ∧ -Real.log (pBar k₀) ≤ ρ := by
  have hkl : InformationTheory.discreteKLDiv (Pi.single k₀ 1) pBar = -Real.log (pBar k₀) := by
    rw [InformationTheory.discreteKLDiv_eq_sum, Finset.sum_eq_single k₀]
    · simp [Real.log_inv]
    · intro k _ hk; simp [hk]
    · intro hk; exact (hk (Finset.mem_univ k₀)).elim
  rw [mem_discreteKLBall_iff, hkl]
  refine ⟨fun ⟨_, hsupp, hle⟩ ↦ ⟨?_, hle⟩, fun ⟨hpos, hle⟩ ↦ ⟨single_mem_simplex k₀, ?_, hle⟩⟩
  · have hne : pBar k₀ ≠ 0 := fun h0 ↦ by simpa using hsupp k₀ h0
    exact lt_of_le_of_ne (hpBar.1 k₀) (Ne.symm hne)
  · intro k hk
    by_cases hkk₀ : k = k₀
    · subst hkk₀; linarith
    · simp [hkk₀]

/-- On a `[Unique κ]` state space, `discreteKLBall pBar ρ` collapses to `{pBar}`. -/
theorem discreteKLBall_unique {κ : Type*} [Fintype κ] [Unique κ]
    {pBar : κ → ℝ} (hpBar : (∀ k, 0 ≤ pBar k) ∧ ∑ k, pBar k = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    discreteKLBall pBar ρ = {pBar} := by
  ext p
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ self_mem_discreteKLBall hpBar hρ⟩
  have hp1 := hp.1.2
  have hpBar1 := hpBar.2
  rw [Fintype.sum_unique] at hp1 hpBar1
  funext k
  rw [Unique.eq_default k]
  linarith

private lemma fiber_kl_le {α : Type*} {qBar q : α → ℝ}
    (hqBar₀ : ∀ a, 0 ≤ qBar a) (hq₀ : ∀ a, 0 ≤ q a) (hsupp : ∀ a, qBar a = 0 → q a = 0)
    (F : Finset α) :
    (∑ a ∈ F, q a) * Real.log ((∑ a ∈ F, q a) / (∑ a ∈ F, qBar a)) ≤
      ∑ a ∈ F, q a * Real.log (q a / qBar a) := by
  classical
  set P := ∑ a ∈ F, q a
  set Q := ∑ a ∈ F, qBar a
  have hP_nn : 0 ≤ P := Finset.sum_nonneg fun a _ ↦ hq₀ a
  rcases eq_or_lt_of_le hP_nn with hP0 | hP_pos
  · have hqa0 : ∀ a ∈ F, q a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hq₀ a).1 hP0.symm
    have hrhs : ∑ a ∈ F, q a * Real.log (q a / qBar a) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [hqa0 a ha]
    rw [← hP0, zero_mul, hrhs]
  · set I := F.filter (fun a ↦ 0 < q a)
    have hPI : ∑ a ∈ I, q a = P := by
      have hsplit := Finset.sum_filter_add_sum_filter_not F (fun a ↦ 0 < q a) q
      have hzero : ∑ a ∈ F.filter (fun a ↦ ¬ 0 < q a), q a = 0 :=
        Finset.sum_eq_zero fun a ha ↦
          le_antisymm (not_lt.1 (Finset.mem_filter.1 ha).2) (hq₀ a)
      linarith
    have hI_ne : I.Nonempty := by
      by_contra hI_empty
      rw [Finset.not_nonempty_iff_eq_empty.1 hI_empty, Finset.sum_empty] at hPI
      linarith
    have hq_pos : ∀ a ∈ I, 0 < q a := fun a ha ↦ (Finset.mem_filter.1 ha).2
    have hqBar_pos : ∀ a ∈ I, 0 < qBar a := fun a ha ↦ by
      have hne : qBar a ≠ 0 := fun h0 ↦ (hq_pos a ha).ne' (hsupp a h0)
      exact lt_of_le_of_ne (hqBar₀ a) (Ne.symm hne)
    set QI := ∑ a ∈ I, qBar a
    have hQI_pos : 0 < QI := Finset.sum_pos hqBar_pos hI_ne
    have hQI_le_Q : QI ≤ Q := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun a _ _ ↦ hqBar₀ a)
    have hpersp := (TauCeti.realPerspective_sum_le convexOn_neg_log_Ioi hI_ne hq_pos
      (fun a ha ↦ mul_pos (inv_pos.2 (hq_pos a ha)) (hqBar_pos a ha))).2
    have hPI_pos : 0 < ∑ a ∈ I, q a := hPI.symm ▸ hP_pos
    rw [TauCeti.realPerspective_of_pos _ hPI_pos] at hpersp
    have hpersp_rhs : ∑ a ∈ I, TauCeti.realPerspective (fun z ↦ -Real.log z) (qBar a, q a) =
        ∑ a ∈ I, q a * Real.log (q a / qBar a) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [TauCeti.realPerspective_of_pos _ (hq_pos a ha)]
      simp only [smul_eq_mul, ← Real.log_inv, inv_mul_eq_div, inv_div]
    rw [hpersp_rhs, hPI] at hpersp
    simp only [smul_eq_mul, ← Real.log_inv, inv_mul_eq_div, inv_div] at hpersp
    have hlog_le : Real.log (P / Q) ≤ Real.log (P / QI) :=
      Real.log_le_log (div_pos hP_pos (hQI_pos.trans_le hQI_le_Q))
        (div_le_div_of_nonneg_left hP_pos.le hQI_pos hQI_le_Q)
    have hrhs_eq : ∑ a ∈ I, q a * Real.log (q a / qBar a) =
        ∑ a ∈ F, q a * Real.log (q a / qBar a) := by
      rw [← Finset.sum_filter_add_sum_filter_not F (fun a ↦ 0 < q a)]
      have hzero : ∑ a ∈ F.filter (fun a ↦ ¬ 0 < q a), q a * Real.log (q a / qBar a) = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by
          have hqa : q a = 0 := le_antisymm (not_lt.1 (Finset.mem_filter.1 ha).2) (hq₀ a)
          simp [hqa]
      linarith
    exact (mul_le_mul_of_nonneg_left hlog_le hP_pos.le).trans (hpersp.trans_eq hrhs_eq)

/-- **Data-processing / coarse-graining invariance**: pushing `q ∈ discreteKLBall qBar ρ` and
a simplex distribution `qBar : α → ℝ` forward along any map `f : α → κ` preserves membership in
the KL ambiguity ball of radius `ρ`. -/
theorem pushforward_mem_discreteKLBall {κ α : Type*} [Fintype κ] [Fintype α] [DecidableEq κ]
    (f : α → κ) {qBar q : α → ℝ} (hqBar : (∀ a, 0 ≤ qBar a) ∧ ∑ a, qBar a = 1) {ρ : ℝ}
    (hq : q ∈ discreteKLBall qBar ρ) :
    (fun k ↦ ∑ a with f a = k, q a) ∈ discreteKLBall (fun k ↦ ∑ a with f a = k, qBar a) ρ := by
  refine ⟨⟨fun k ↦ Finset.sum_nonneg fun a _ ↦ hq.1.1 a, ?_⟩, fun k hk ↦ ?_, ?_⟩
  · rw [Finset.sum_fiberwise_of_maps_to (fun a _ ↦ Finset.mem_univ (f a)), hq.1.2]
  · have hqBar0 : ∀ a ∈ Finset.univ.filter (fun a ↦ f a = k), qBar a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hqBar.1 a).1 hk
    exact Finset.sum_eq_zero fun a ha ↦ hq.2.1 a (hqBar0 a ha)
  · rw [InformationTheory.discreteKLDiv_eq_sum]
    calc ∑ k, (∑ a with f a = k, q a) *
            Real.log ((∑ a with f a = k, q a) / (∑ a with f a = k, qBar a))
        ≤ ∑ k, ∑ a with f a = k, q a * Real.log (q a / qBar a) :=
          Finset.sum_le_sum fun k _ ↦
            fiber_kl_le hqBar.1 hq.1.1 hq.2.1 (Finset.univ.filter (fun a ↦ f a = k))
      _ = InformationTheory.discreteKLDiv q qBar := by
          rw [Finset.sum_fiberwise_of_maps_to (fun a _ ↦ Finset.mem_univ (f a)),
            ← InformationTheory.discreteKLDiv_eq_sum]
      _ ≤ ρ := hq.2.2

end DiscreteKLBall

/-! ### 2. Exponential perspective function and Hessian convexity -/

section ExpPerspective

/-- The one-dimensional exponential perspective function `(x, y) ↦ x * exp (y / x - 1)` for
`0 < x`, extended by `0` on `x ≤ 0`. -/
@[expose] def expPerspective (x y : ℝ) : ℝ :=
  if 0 < x then x * Real.exp (y / x - 1) else 0

/-- Definitional unfolding of `expPerspective`. -/
lemma expPerspective_def (x y : ℝ) :
    expPerspective x y = if 0 < x then x * Real.exp (y / x - 1) else 0 := rfl

/-- On `0 < x`, `expPerspective x y` equals `x * Real.exp (y / x - 1)`. -/
@[simp] lemma expPerspective_of_pos {x : ℝ} (hx : 0 < x) (y : ℝ) :
    expPerspective x y = x * Real.exp (y / x - 1) := by
  simp [expPerspective, hx]

/-- At `x = 0`, `expPerspective 0 y` vanishes. -/
@[simp] lemma expPerspective_zero (y : ℝ) : expPerspective 0 y = 0 := by
  simp [expPerspective]

/-- For `x ≤ 0`, `expPerspective x y` vanishes. -/
lemma expPerspective_of_nonpos {x : ℝ} (hx : x ≤ 0) (y : ℝ) : expPerspective x y = 0 := by
  simp [expPerspective, not_lt.2 hx]

/-- `expPerspective x y` is nonnegative everywhere. -/
lemma expPerspective_nonneg (x y : ℝ) : 0 ≤ expPerspective x y := by
  by_cases hx : 0 < x
  · rw [expPerspective_of_pos hx]; positivity
  · rw [expPerspective_of_nonpos (not_lt.1 hx)]

/-- Identification of `expPerspective x y` with `TauCeti.realPerspective (fun z ↦ exp (z - 1))`
evaluated at `(y, x)`. -/
theorem expPerspective_eq_realPerspective (x y : ℝ) :
    expPerspective x y = TauCeti.realPerspective (fun z ↦ Real.exp (z - 1)) (y, x) := by
  rw [expPerspective_def, TauCeti.realPerspective_def]
  simp only [smul_eq_mul, inv_mul_eq_div]

/-- For `0 < x`, `y ↦ expPerspective x y` is strictly increasing on `ℝ`. -/
theorem strictMonoOn_expPerspective_right {x : ℝ} (hx : 0 < x) :
    StrictMono (fun y ↦ expPerspective x y) := by
  intro y₁ y₂ hy
  dsimp only
  rw [expPerspective_of_pos hx, expPerspective_of_pos hx]
  exact mul_lt_mul_of_pos_left
    (Real.exp_strictMono (sub_lt_sub_right (div_lt_div_of_pos_right hy hx) 1)) hx

/-- For `0 ≤ x`, `y ↦ expPerspective x y` is monotone nondecreasing on `ℝ`. -/
theorem monotone_expPerspective_right {x : ℝ} (hx : 0 ≤ x) :
    Monotone (fun y ↦ expPerspective x y) := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · intro _ _ _; simp
  · exact (strictMonoOn_expPerspective_right hx').monotone

/-- Joint convexity of `(x, y) ↦ expPerspective x y` on the open half-plane `{p : ℝ × ℝ | 0 < p.1}`.
-/
theorem convexOn_expPerspective :
    ConvexOn ℝ {p : ℝ × ℝ | 0 < p.1} (fun p ↦ expPerspective p.1 p.2) := by
  have hshift : ConvexOn ℝ Set.univ (fun z : ℝ ↦ Real.exp (z - 1)) := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have harg : a * (z₁ - 1) + b * (z₂ - 1) = (a * z₁ + b * z₂) - 1 := by
      calc a * (z₁ - 1) + b * (z₂ - 1)
          = a * z₁ + b * z₂ - (a + b) := by ring
        _ = (a * z₁ + b * z₂) - 1 := by rw [hab]
    simpa only [smul_eq_mul, harg] using
      convexOn_exp.2 (Set.mem_univ (z₁ - 1)) (Set.mem_univ (z₂ - 1)) ha hb hab
  have hpersp := TauCeti.convexOn_realPerspective hshift
  refine ⟨?_, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hp₁ hp₂ ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; simp [hab, hp₂]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hp₁) (mul_nonneg hb hp₂.le)
  · have hq₁ : (p₁.2, p₁.1) ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2⁻¹ • q.1 ∈ Set.univ} := ⟨hp₁, trivial⟩
    have hq₂ : (p₂.2, p₂.1) ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2⁻¹ • q.1 ∈ Set.univ} := ⟨hp₂, trivial⟩
    have hineq := hpersp.2 hq₁ hq₂ ha hb hab
    have hswap : a • (p₁.2, p₁.1) + b • (p₂.2, p₂.1) =
        ((a • p₁ + b • p₂).2, (a • p₁ + b • p₂).1) := by
      ext <;> simp [smul_eq_mul]
    rw [hswap, ← expPerspective_eq_realPerspective, ← expPerspective_eq_realPerspective,
      ← expPerspective_eq_realPerspective] at hineq
    exact hineq

/-- Positive semidefiniteness of the Hessian quadratic form of `expPerspective` for `0 < x`. -/
theorem expPerspective_hessian_quadForm_nonneg {x : ℝ} (hx : 0 < x) (y v₁ v₂ : ℝ) :
    0 ≤ v₁ ^ 2 * (y ^ 2 / x ^ 3 * Real.exp (y / x - 1)) +
      2 * v₁ * v₂ * (-y / x ^ 2 * Real.exp (y / x - 1)) +
      v₂ ^ 2 * (1 / x * Real.exp (y / x - 1)) := by
  have hid :
      v₁ ^ 2 * (y ^ 2 / x ^ 3 * Real.exp (y / x - 1)) +
        2 * v₁ * v₂ * (-y / x ^ 2 * Real.exp (y / x - 1)) +
        v₂ ^ 2 * (1 / x * Real.exp (y / x - 1)) =
        (Real.exp (y / x - 1) / x ^ 3) * (v₁ * y - v₂ * x) ^ 2 := by
    field_simp [hx.ne']
    ring
  rw [hid]
  positivity

end ExpPerspective

/-! ### 3. KL-ball worst-case expectation duality -/

section KLDuality

/-- Lagrangian dual objective for worst-case expectation over `discreteKLBall pBar ρ`:
`μ + ρ * ν + ∑ k, pBar k * expPerspective ν (c k - μ)`. -/
@[expose] def klDualObj {κ : Type*} [Fintype κ] (pBar : κ → ℝ) (ρ : ℝ) (c : κ → ℝ) (μ ν : ℝ) : ℝ :=
  μ + ρ * ν + ∑ k, pBar k * expPerspective ν (c k - μ)

/-- Definitional unfolding of `klDualObj`. -/
lemma klDualObj_def {κ : Type*} [Fintype κ] (pBar : κ → ℝ) (ρ : ℝ) (c : κ → ℝ) (μ ν : ℝ) :
    klDualObj pBar ρ c μ ν = μ + ρ * ν + ∑ k, pBar k * expPerspective ν (c k - μ) := rfl

/-- Expansion of `klDualObj` for strictly positive multiplier `0 < ν`. -/
lemma klDualObj_of_pos {κ : Type*} [Fintype κ] (pBar : κ → ℝ) (ρ : ℝ) (c : κ → ℝ) (μ : ℝ)
    {ν : ℝ} (hν : 0 < ν) :
    klDualObj pBar ρ c μ ν = μ + ρ * ν + ∑ k, pBar k * (ν * Real.exp ((c k - μ) / ν - 1)) := by
  simp [klDualObj_def, expPerspective_of_pos hν]

private lemma fenchel_young_kl_exp {u b w ν : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hub : b = 0 → u = 0) (hν : 0 < ν) :
    u * w ≤ ν * (u * Real.log (u / b)) + b * (ν * Real.exp (w / ν - 1)) := by
  rcases eq_or_lt_of_le hu with rfl | hu'
  · simp only [zero_mul, zero_div, Real.log_zero, mul_zero, zero_add]
    positivity
  · have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm (mt hub hu'.ne'))
    set t := w / ν - 1 - Real.log (u / b)
    have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have hexp_eq : Real.exp t = (b / u) * Real.exp (w / ν - 1) := by
      simp only [t]
      rw [Real.exp_sub, Real.exp_log (div_pos hu' hb')]
      field_simp [hu'.ne', hb'.ne']
    rw [hexp_eq] at hexp_ge
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (mul_pos hν hu').le
    have hlhs : (ν * u) * (t + 1) = u * w - ν * (u * Real.log (u / b)) := by
      simp only [t]
      field_simp [hν.ne']
      ring
    have hrhs : (ν * u) * ((b / u) * Real.exp (w / ν - 1)) = b * (ν * Real.exp (w / ν - 1)) := by
      field_simp [hu'.ne']
    linarith

/-- **Weak duality (strictly positive multiplier)**: for every `p ∈ discreteKLBall pBar ρ`,
`μ : ℝ`, and `0 < ν`, `∑ k, p k * c k ≤ klDualObj pBar ρ c μ ν`. -/
theorem sum_mul_le_klDualObj {κ : Type*} [Fintype κ] {pBar p : κ → ℝ}
    (hpBar : (∀ k, 0 ≤ pBar k) ∧ ∑ k, pBar k = 1) {ρ : ℝ} (hp : p ∈ discreteKLBall pBar ρ)
    (c : κ → ℝ) (μ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ∑ k, p k * c k ≤ klDualObj pBar ρ c μ ν := by
  rw [klDualObj_of_pos pBar ρ c μ hν]
  have hsum : ∑ k, p k * (c k - μ) ≤
      ν * InformationTheory.discreteKLDiv p pBar +
        ∑ k, pBar k * (ν * Real.exp ((c k - μ) / ν - 1)) := by
    rw [InformationTheory.discreteKLDiv_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦
      fenchel_young_kl_exp (hp.1.1 k) (hpBar.1 k) (hp.2.1 k) hν
  have hlhs : ∑ k, p k * (c k - μ) = (∑ k, p k * c k) - μ := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.1.2, one_mul]
  have hkl : ν * InformationTheory.discreteKLDiv p pBar ≤ ρ * ν := by
    rw [mul_comm ρ ν]
    exact mul_le_mul_of_nonneg_left hp.2.2 hν.le
  linarith

/-- **Weak duality (nonnegative multiplier on the perspective closure)**: for `0 ≤ ν` with
`ν = 0 → ∀ k, 0 < pBar k → c k ≤ μ`, `∑ k, p k * c k ≤ klDualObj pBar ρ c μ ν`. -/
theorem sum_mul_le_klDualObj_of_nonneg {κ : Type*} [Fintype κ] {pBar p : κ → ℝ}
    (hpBar : (∀ k, 0 ≤ pBar k) ∧ ∑ k, pBar k = 1) {ρ : ℝ} (hp : p ∈ discreteKLBall pBar ρ)
    (c : κ → ℝ) (μ : ℝ) {ν : ℝ} (hν : 0 ≤ ν) (hzero : ν = 0 → ∀ k, 0 < pBar k → c k ≤ μ) :
    ∑ k, p k * c k ≤ klDualObj pBar ρ c μ ν := by
  rcases eq_or_lt_of_le hν with rfl | hν'
  · rw [klDualObj_def]
    simp only [mul_zero, add_zero, expPerspective_zero, Finset.sum_const_zero]
    have hle : ∑ k, p k * c k ≤ ∑ k, p k * μ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hk0 : pBar k = 0
      · simp [hp.2.1 k hk0]
      · have hpos : 0 < pBar k := lt_of_le_of_ne (hpBar.1 k) (Ne.symm hk0)
        exact mul_le_mul_of_nonneg_left (hzero rfl k hpos) (hp.1.1 k)
    calc ∑ k, p k * c k ≤ ∑ k, p k * μ := hle
      _ = (∑ k, p k) * μ := (Finset.sum_mul _ _ _).symm
      _ = μ := by rw [hp.1.2, one_mul]
  · exact sum_mul_le_klDualObj hpBar hp c μ hν'

private lemma support_nonempty_of_mem_simplex {κ : Type*} [Fintype κ] {pBar : κ → ℝ}
    (hpBar : (∀ k, 0 ≤ pBar k) ∧ ∑ k, pBar k = 1) :
    (Finset.univ.filter (fun k ↦ 0 < pBar k)).Nonempty := by
  rw [Finset.filter_nonempty_iff]
  by_contra! h
  have hsum : ∑ k, pBar k = 0 := Finset.sum_eq_zero fun k _ ↦
    le_antisymm (h k (Finset.mem_univ k)) (hpBar.1 k)
  linarith [hpBar.2]

private def tiltPartition {κ : Type*} [Fintype κ] (pBar c : κ → ℝ)
    (M β : ℝ) : ℝ :=
  ∑ k, pBar k * Real.exp (β * (c k - M))

private def tiltDist {κ : Type*} [Fintype κ] (pBar c : κ → ℝ)
    (M β : ℝ) (k : κ) : ℝ :=
  pBar k * Real.exp (β * (c k - M)) / tiltPartition pBar c M β

private lemma tiltPartition_pos {κ : Type*} [Fintype κ] {pBar : κ → ℝ}
    (hpBar : (∀ k, 0 ≤ pBar k) ∧ ∑ k, pBar k = 1) (c : κ → ℝ) (β : ℝ) :
    let hS := support_nonempty_of_mem_simplex hpBar
    let M := (Finset.univ.filter (fun k ↦ 0 < pBar k)).sup' hS c
    0 < tiltPartition pBar c M β := by
  intro hS M
  obtain ⟨k₀, hk₀S, hk₀M⟩ := Finset.exists_mem_eq_sup' hS c
  have hk₀_pos : 0 < pBar k₀ := (Finset.mem_filter.1 hk₀S).2
  have hterm : 0 < pBar k₀ * Real.exp (β * (c k₀ - M)) := by
    rw [← hk₀M, sub_self, mul_zero, Real.exp_zero, mul_one]
    exact hk₀_pos
  unfold tiltPartition
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun k ↦ pBar k * Real.exp (β * (c k - M)))
      (fun k _ ↦ mul_nonneg (hpBar.1 k) (Real.exp_nonneg _)) (Finset.mem_univ k₀))

private lemma tiltDist_mem_simplex {κ : Type*} [Fintype κ] {pBar : κ → ℝ}
    (hpBar : (∀ k, 0 ≤ pBar k) ∧ ∑ k, pBar k = 1) (c : κ → ℝ) (β : ℝ) :
    let hS := support_nonempty_of_mem_simplex hpBar
    let M := (Finset.univ.filter (fun k ↦ 0 < pBar k)).sup' hS c
    tiltDist pBar c M β ∈ {p : κ → ℝ | (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1} := by
  intro hS M
  have hZ : 0 < tiltPartition pBar c M β := tiltPartition_pos hpBar c β
  refine ⟨fun k ↦ div_nonneg (mul_nonneg (hpBar.1 k) (Real.exp_nonneg _)) hZ.le, ?_⟩
  simp only [tiltDist, ← Finset.sum_div]
  exact div_self hZ.ne'

private lemma tiltDist_kl_identity {κ : Type*} [Fintype κ] {pBar : κ → ℝ}
    (hpBar : (∀ k, 0 ≤ pBar k) ∧ ∑ k, pBar k = 1) (c : κ → ℝ) :
    let hS := support_nonempty_of_mem_simplex hpBar
    let M := (Finset.univ.filter (fun k ↦ 0 < pBar k)).sup' hS c
    ∀ β : ℝ, InformationTheory.discreteKLDiv (tiltDist pBar c M β) pBar =
      β * ((∑ k, tiltDist pBar c M β k * c k) - M) -
        Real.log (tiltPartition pBar c M β) := by
  intro hS M β
  have hZ : 0 < tiltPartition pBar c M β := tiltPartition_pos hpBar c β
  have hp_simp := tiltDist_mem_simplex hpBar c β
  rw [InformationTheory.discreteKLDiv_eq_sum]
  have hterm : ∀ k : κ,
      tiltDist pBar c M β k * Real.log (tiltDist pBar c M β k / pBar k) =
        tiltDist pBar c M β k * (β * (c k - M) - Real.log (tiltPartition pBar c M β)) := by
    intro k
    by_cases hk0 : pBar k = 0
    · simp [tiltDist, hk0]
    · have hdiv : tiltDist pBar c M β k / pBar k =
          Real.exp (β * (c k - M)) / tiltPartition pBar c M β := by
        simp only [tiltDist]
        field_simp [hk0]
      rw [hdiv, Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
  simp_rw [hterm]
  calc ∑ k, tiltDist pBar c M β k * (β * (c k - M) - Real.log (tiltPartition pBar c M β))
      = β * (∑ k, tiltDist pBar c M β k * c k) - β * M * (∑ k, tiltDist pBar c M β k) -
          (∑ k, tiltDist pBar c M β k) * Real.log (tiltPartition pBar c M β) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = β * ((∑ k, tiltDist pBar c M β k * c k) - M) -
          Real.log (tiltPartition pBar c M β) := by
        rw [hp_simp.2]; ring

/-- **Interior primal-dual attainment**: when `0 < ρ < -Real.log (∑ k with c k = M, pBar k)` where
`M` is the maximum of `c` on `{k | 0 < pBar k}`, there exist `pStar ∈ discreteKLBall pBar ρ`,
`μStar : ℝ`, and `0 < νStar` attaining `∑ k, pStar k * c k = klDualObj pBar ρ c μStar νStar`. -/
theorem exists_klDualObj_eq_of_lt_maxRadius {κ : Type*} [Fintype κ] [DecidableEq ℝ]
    {pBar : κ → ℝ} (hpBar : (∀ k, 0 ≤ pBar k) ∧ ∑ k, pBar k = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (c : κ → ℝ)
    (hS : (Finset.univ.filter (fun k ↦ 0 < pBar k)).Nonempty :=
      Finset.filter_nonempty_iff.2 (by
        by_contra! h
        have hsum : ∑ k, pBar k = 0 := Finset.sum_eq_zero fun k _ ↦
          le_antisymm (h k (Finset.mem_univ k)) (hpBar.1 k)
        linarith [hpBar.2]))
    (hρ_lt : ρ < -Real.log (∑ k with c k =
      (Finset.univ.filter (fun k ↦ 0 < pBar k)).sup' hS c, pBar k)) :
    ∃ (pStar : κ → ℝ) (μStar νStar : ℝ),
      pStar ∈ discreteKLBall pBar ρ ∧ 0 < νStar ∧
        ∑ k, pStar k * c k = klDualObj pBar ρ c μStar νStar := by
  set S := Finset.univ.filter (fun k ↦ 0 < pBar k)
  set M := S.sup' hS c
  set pMax := ∑ k with c k = M, pBar k
  obtain ⟨k₀, hk₀S, hk₀M⟩ := Finset.exists_mem_eq_sup' hS c
  have hk₀_pos : 0 < pBar k₀ := (Finset.mem_filter.1 hk₀S).2
  have hpMax_pos : 0 < pMax :=
    lt_of_lt_of_le hk₀_pos (Finset.single_le_sum (fun k _ ↦ hpBar.1 k)
      (Finset.mem_filter.2 ⟨Finset.mem_univ k₀, hk₀M.symm⟩))
  have hpMax_lt_exp : pMax < Real.exp (-ρ) := by
    have hlog : Real.log pMax < -ρ := by linarith
    calc pMax = Real.exp (Real.log pMax) := (Real.exp_log hpMax_pos).symm
      _ < Real.exp (-ρ) := Real.exp_strictMono hlog
  have hpMax_lt_one : pMax < 1 :=
    hpMax_lt_exp.trans (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hρ))
  set Ssub := S.filter (fun k ↦ c k < M)
  have hSsub_ne : Ssub.Nonempty := by
    by_contra hSsub_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hSsub_empty
    have hS_eq : S ⊆ Finset.univ.filter (fun k ↦ c k = M) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ k, le_antisymm (Finset.le_sup' c (Finset.mem_filter.2 hk)) ?_⟩
      by_contra hlt
      have hmem : k ∈ Ssub :=
        Finset.mem_filter.2 ⟨Finset.mem_filter.2 hk, not_le.1 hlt⟩
      rw [hSsub_empty] at hmem
      exact Finset.notMem_empty k hmem
    have hsum_S : ∑ k ∈ S, pBar k = 1 := by
      rw [← hpBar.2, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ 0 < pBar k)]
      have hzero : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ 0 < pBar k), pBar k = 0 :=
        Finset.sum_eq_zero fun k hk ↦
          le_antisymm (not_lt.1 (Finset.mem_filter.1 hk).2) (hpBar.1 k)
      linarith
    have h1_le : 1 ≤ pMax := hsum_S ▸ Finset.sum_le_sum_of_subset_of_nonneg hS_eq
      (fun k _ _ ↦ hpBar.1 k)
    linarith
  set δ := M - Ssub.sup' hSsub_ne c
  have hδ_pos : 0 < δ := by
    obtain ⟨k₁, hk₁, hk₁_eq⟩ := Finset.exists_mem_eq_sup' hSsub_ne c
    have hck₁ : c k₁ < M := (Finset.mem_filter.1 hk₁).2
    linarith
  set Δ := M - Ssub.inf' hSsub_ne c
  have hΔ_nonneg : 0 ≤ Δ := by
    obtain ⟨k₁, hk₁, hk₁_eq⟩ := Finset.exists_mem_eq_inf' hSsub_ne c
    have hk₁S : k₁ ∈ S := (Finset.mem_filter.1 hk₁).1
    have hck₁ : c k₁ ≤ M := Finset.le_sup' c hk₁S
    linarith
  have hZ_le : ∀ β : ℝ, 0 ≤ β → tiltPartition pBar c M β ≤ pMax + Real.exp (-β * δ) := by
    intro β hβ
    rw [tiltPartition, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ c k = M)]
    have hfirst : ∑ k ∈ Finset.univ.filter (fun k ↦ c k = M),
        pBar k * Real.exp (β * (c k - M)) = pMax := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [(Finset.mem_filter.1 hk).2, sub_self, mul_zero, Real.exp_zero, mul_one]
    have hsecond : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ c k = M),
        pBar k * Real.exp (β * (c k - M)) ≤ Real.exp (-β * δ) := by
      calc ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ c k = M), pBar k * Real.exp (β * (c k - M))
          ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ c k = M), pBar k * Real.exp (-β * δ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            by_cases hkS : k ∈ S
            · have hkSsub : k ∈ Ssub :=
                Finset.mem_filter.2 ⟨hkS, lt_of_le_of_ne (Finset.le_sup' c hkS)
                  (Finset.mem_filter.1 hk).2⟩
              have hck : c k ≤ Ssub.sup' hSsub_ne c := Finset.le_sup' c hkSsub
              have hexp_le : Real.exp (β * (c k - M)) ≤ Real.exp (-β * δ) := by
                apply Real.exp_le_exp.2
                have : c k - M ≤ -δ := by simp only [δ]; linarith
                nlinarith
              exact mul_le_mul_of_nonneg_left hexp_le (hpBar.1 k)
            · have hk_not_pos : ¬ 0 < pBar k :=
                fun hpos ↦ hkS (Finset.mem_filter.2 ⟨Finset.mem_univ k, hpos⟩)
              have hp0 : pBar k = 0 := le_antisymm (not_lt.1 hk_not_pos) (hpBar.1 k)
              simp [hp0]
        _ = (∑ k ∈ Finset.univ.filter (fun k ↦ ¬ c k = M), pBar k) * Real.exp (-β * δ) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * Real.exp (-β * δ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
            calc ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ c k = M), pBar k
                ≤ ∑ k, pBar k := Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.filter_subset _ _) (fun k _ _ ↦ hpBar.1 k)
              _ = 1 := hpBar.2
        _ = Real.exp (-β * δ) := one_mul _
    linarith
  have hgap_le : ∀ β : ℝ, 0 ≤ β →
      β * (M - ∑ k, tiltDist pBar c M β k * c k) ≤
        (Δ / pMax) * (β * Real.exp (-β * δ)) := by
    intro β hβ
    have hZ : 0 < tiltPartition pBar c M β := tiltPartition_pos hpBar c β
    have hp_simp := tiltDist_mem_simplex hpBar c β
    have hpMax_le_Z : pMax ≤ tiltPartition pBar c M β := by
      calc pMax = ∑ k ∈ Finset.univ.filter (fun k ↦ c k = M),
              pBar k * Real.exp (β * (c k - M)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [(Finset.mem_filter.1 hk).2, sub_self, mul_zero, Real.exp_zero, mul_one]
        _ ≤ tiltPartition pBar c M β := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) (fun k _ _ ↦ mul_nonneg (hpBar.1 k) (Real.exp_nonneg _))
    have hdiff : M - ∑ k, tiltDist pBar c M β k * c k =
        ∑ k, tiltDist pBar c M β k * (M - c k) := by
      calc M - ∑ k, tiltDist pBar c M β k * c k
          = (∑ k, tiltDist pBar c M β k) * M - ∑ k, tiltDist pBar c M β k * c k := by
            rw [hp_simp.2, one_mul]
        _ = ∑ k, tiltDist pBar c M β k * (M - c k) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiff, Finset.mul_sum]
    calc ∑ k, β * (tiltDist pBar c M β k * (M - c k))
        ≤ ∑ k, pBar k * ((Δ / pMax) * (β * Real.exp (-β * δ))) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hkS : k ∈ S
          · by_cases hkM : c k = M
            · simp only [hkM, sub_self, mul_zero]
              exact mul_nonneg (hpBar.1 k) (mul_nonneg (div_nonneg hΔ_nonneg hpMax_pos.le)
                (mul_nonneg hβ (Real.exp_nonneg _)))
            · have hkSsub : k ∈ Ssub :=
                Finset.mem_filter.2 ⟨hkS, lt_of_le_of_ne (Finset.le_sup' c hkS) hkM⟩
              have hck_upper : c k ≤ Ssub.sup' hSsub_ne c := Finset.le_sup' c hkSsub
              have hck_lower : Ssub.inf' hSsub_ne c ≤ c k := Finset.inf'_le c hkSsub
              have hMc_le : M - c k ≤ Δ := by simp only [Δ]; linarith
              have hMc_nn : 0 ≤ M - c k := sub_nonneg.2 (Finset.le_sup' c hkS)
              have hexp_le : Real.exp (β * (c k - M)) ≤ Real.exp (-β * δ) := by
                apply Real.exp_le_exp.2
                have : c k - M ≤ -δ := by simp only [δ]; linarith
                nlinarith
              have htilt_le : tiltDist pBar c M β k ≤ pBar k * Real.exp (-β * δ) / pMax := by
                simp only [tiltDist]
                exact div_le_div₀ (mul_nonneg (hpBar.1 k) (Real.exp_nonneg _))
                  (mul_le_mul_of_nonneg_left hexp_le (hpBar.1 k)) hpMax_pos hpMax_le_Z
              have hterm_nn : 0 ≤ pBar k * Real.exp (-β * δ) / pMax :=
                div_nonneg (mul_nonneg (hpBar.1 k) (Real.exp_nonneg _)) hpMax_pos.le
              have hprod : tiltDist pBar c M β k * (M - c k) ≤
                  (pBar k * Real.exp (-β * δ) / pMax) * Δ :=
                (mul_le_mul_of_nonneg_right htilt_le hMc_nn).trans
                  (mul_le_mul_of_nonneg_left hMc_le hterm_nn)
              calc β * (tiltDist pBar c M β k * (M - c k))
                  ≤ β * ((pBar k * Real.exp (-β * δ) / pMax) * Δ) :=
                    mul_le_mul_of_nonneg_left hprod hβ
                _ = pBar k * ((Δ / pMax) * (β * Real.exp (-β * δ))) := by ring
          · have hk_not_pos : ¬ 0 < pBar k :=
              fun hpos ↦ hkS (Finset.mem_filter.2 ⟨Finset.mem_univ k, hpos⟩)
            have hp0 : pBar k = 0 := le_antisymm (not_lt.1 hk_not_pos) (hpBar.1 k)
            simp [tiltDist, hp0]
      _ = (∑ k, pBar k) * ((Δ / pMax) * (β * Real.exp (-β * δ))) :=
          (Finset.sum_mul _ _ _).symm
      _ = (Δ / pMax) * (β * Real.exp (-β * δ)) := by rw [hpBar.2, one_mul]
  have hexp_decay : ∀ β : ℝ, 0 < β → Real.exp (-β * δ) ≤ 4 / (β * δ) ^ 2 := by
    intro β hβ
    have hhalf : β * δ / 2 ≤ Real.exp (β * δ / 2) := by
      linarith [Real.add_one_le_exp (β * δ / 2)]
    have hsq : (β * δ) ^ 2 / 4 ≤ Real.exp (β * δ) := by
      have hpos : 0 ≤ β * δ / 2 := by positivity
      calc (β * δ) ^ 2 / 4 = (β * δ / 2) ^ 2 := by ring
        _ ≤ (Real.exp (β * δ / 2)) ^ 2 := pow_le_pow_left₀ hpos hhalf 2
        _ = Real.exp (β * δ) := by rw [← Real.exp_nat_mul]; ring_nf
    have hpos_sq : 0 < (β * δ) ^ 2 / 4 := by positivity
    rw [show -β * δ = -(β * δ) by ring, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc (4 / (β * δ) ^ 2)⁻¹ = (β * δ) ^ 2 / 4 := by field_simp [hβ.ne', hδ_pos.ne']
      _ ≤ Real.exp (β * δ) := hsq
  set ε := Real.exp (-ρ) - pMax
  have hε_pos : 0 < ε := sub_pos.2 hpMax_lt_exp
  set η := -Real.log (pMax + ε / 2) - ρ
  have hpMax_mid_pos : 0 < pMax + ε / 2 := by linarith
  have hpMax_mid_lt : pMax + ε / 2 < Real.exp (-ρ) := by simp only [ε]; linarith
  have hη_pos : 0 < η := by
    have hlog : Real.log (pMax + ε / 2) < -ρ := by
      rw [← Real.log_exp (-ρ)]
      exact Real.log_lt_log hpMax_mid_pos hpMax_mid_lt
    simp only [η]; linarith
  set C := (Δ / pMax) * (4 / δ ^ 2)
  have hC_nn : 0 ≤ C := by positivity
  set β₁ := max (8 / (ε * δ ^ 2) + 1) ((C + 1) / η + 1)
  have hβ₁_pos : 0 < β₁ := by positivity
  have hβ₁_ge_one : 1 ≤ β₁ :=
    le_trans (le_add_of_nonneg_left (by positivity)) (le_max_left _ _)
  have hβ₁_ge1 : 8 / (ε * δ ^ 2) < β₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hβ₁_ge2 : (C + 1) / η < β₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hexp₁_le : Real.exp (-β₁ * δ) ≤ ε / 2 := by
    refine (hexp_decay β₁ hβ₁_pos).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmul : 8 < β₁ * (ε * δ ^ 2) := (div_lt_iff₀ (by positivity)).1 hβ₁_ge1
    have hscale : ε * δ ^ 2 * β₁ ≤ ε * (β₁ * δ) ^ 2 := by
      have hid : ε * (β₁ * δ) ^ 2 - ε * δ ^ 2 * β₁ = ε * δ ^ 2 * β₁ * (β₁ - 1) := by ring
      have hdiff_nn : 0 ≤ ε * δ ^ 2 * β₁ * (β₁ - 1) := by
        have : 0 ≤ β₁ - 1 := sub_nonneg.2 hβ₁_ge_one
        positivity
      linarith
    linarith
  have hgap₁_lt : (Δ / pMax) * (β₁ * Real.exp (-β₁ * δ)) < η := by
    have h1 : β₁ * Real.exp (-β₁ * δ) ≤ 4 / (β₁ * δ ^ 2) := by
      calc β₁ * Real.exp (-β₁ * δ) ≤ β₁ * (4 / (β₁ * δ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hexp_decay β₁ hβ₁_pos) hβ₁_pos.le
        _ = 4 / (β₁ * δ ^ 2) := by field_simp [hβ₁_pos.ne', hδ_pos.ne']
    have h2 : (Δ / pMax) * (β₁ * Real.exp (-β₁ * δ)) ≤ C / β₁ := by
      calc (Δ / pMax) * (β₁ * Real.exp (-β₁ * δ))
          ≤ (Δ / pMax) * (4 / (β₁ * δ ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C / β₁ := by simp only [C]; field_simp [hβ₁_pos.ne', hδ_pos.ne']
    have h3 : C / β₁ < η := by
      rw [div_lt_iff₀ hβ₁_pos]
      have hmul : C + 1 < β₁ * η := (div_lt_iff₀ hη_pos).1 hβ₁_ge2
      linarith
    exact lt_of_le_of_lt h2 h3
  set D : ℝ → ℝ := fun β ↦ InformationTheory.discreteKLDiv (tiltDist pBar c M β) pBar
  have hD_cont : ContinuousOn D (Set.Icc 0 β₁) := by
    classical
    have hZ_cont : Continuous (tiltPartition pBar c M) := by
      unfold tiltPartition
      refine Finset.induction_on Finset.univ continuous_const fun a s ha ih ↦ ?_
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.mul continuous_const))).add ih
    have htilt_cont : ∀ k : κ, ContinuousOn (fun β ↦ tiltDist pBar c M β k) (Set.Icc 0 β₁) :=
      fun k ↦ ContinuousOn.div
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_id.mul continuous_const))).continuousOn
        hZ_cont.continuousOn (fun β _ ↦ (tiltPartition_pos hpBar c β).ne')
    simp_rw [D, InformationTheory.discreteKLDiv_eq_sum]
    refine Finset.induction_on Finset.univ continuousOn_const fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact ((continuous_mul_log_div (pBar a)).comp_continuousOn (htilt_cont a)).add ih
  have hD0 : D 0 < ρ := by
    have hZ0 : tiltPartition pBar c M 0 = 1 := by simp [tiltPartition, hpBar.2]
    have ht0 : tiltDist pBar c M 0 = pBar := by ext k; simp [tiltDist, hZ0]
    simp [D, ht0, hρ]
  have hD1 : ρ < D β₁ := by
    have hid := tiltDist_kl_identity hpBar c β₁
    have hZ1_le : tiltPartition pBar c M β₁ ≤ pMax + ε / 2 := by
      linarith [hZ_le β₁ hβ₁_pos.le]
    have hZ1_pos : 0 < tiltPartition pBar c M β₁ := tiltPartition_pos hpBar c β₁
    have hlog_le : Real.log (tiltPartition pBar c M β₁) ≤ Real.log (pMax + ε / 2) :=
      Real.log_le_log hZ1_pos hZ1_le
    have hgap := hgap_le β₁ hβ₁_pos.le
    have hmul_eq : β₁ * ((∑ k, tiltDist pBar c M β₁ k * c k) - M) =
        -(β₁ * (M - ∑ k, tiltDist pBar c M β₁ k * c k)) := by ring
    change ρ < InformationTheory.discreteKLDiv (tiltDist pBar c M β₁) pBar
    rw [hid, hmul_eq]
    simp only [η] at hη_pos hgap₁_lt
    linarith
  obtain ⟨βStar, hβStar_mem, hD_eq⟩ := intermediate_value_Ioo hβ₁_pos.le hD_cont ⟨hD0, hD1⟩
  have hβStar_pos : 0 < βStar := hβStar_mem.1
  set νStar := βStar⁻¹
  have hνStar_pos : 0 < νStar := inv_pos.2 hβStar_pos
  set μStar := M + νStar * (Real.log (tiltPartition pBar c M βStar) - 1)
  set pStar := tiltDist pBar c M βStar
  refine ⟨pStar, μStar, νStar, ⟨tiltDist_mem_simplex hpBar c βStar,
    fun k hk ↦ by simp [pStar, tiltDist, hk], le_of_eq hD_eq⟩, hνStar_pos, ?_⟩
  have hid := tiltDist_kl_identity hpBar c βStar
  change InformationTheory.discreteKLDiv (tiltDist pBar c M βStar) pBar = ρ at hD_eq
  rw [hD_eq] at hid
  have hsum_c : ∑ k, pStar k * c k =
      M + νStar * (Real.log (tiltPartition pBar c M βStar) + ρ) := by
    have hmul : νStar * ρ = (∑ k, pStar k * c k) - M -
        νStar * Real.log (tiltPartition pBar c M βStar) := by
      calc νStar * ρ = νStar * (βStar * ((∑ k, pStar k * c k) - M) -
              Real.log (tiltPartition pBar c M βStar)) := by rw [← hid]
        _ = (νStar * βStar) * ((∑ k, pStar k * c k) - M) -
              νStar * Real.log (tiltPartition pBar c M βStar) := by ring
        _ = (∑ k, pStar k * c k) - M -
              νStar * Real.log (tiltPartition pBar c M βStar) := by
            rw [inv_mul_cancel₀ hβStar_pos.ne', one_mul]
    linarith
  have hdual : klDualObj pBar ρ c μStar νStar =
      M + νStar * (Real.log (tiltPartition pBar c M βStar) + ρ) := by
    rw [klDualObj_of_pos pBar ρ c μStar hνStar_pos]
    have hpersp_sum : ∑ k, pBar k * (νStar * Real.exp ((c k - μStar) / νStar - 1)) = νStar := by
      have hterm : ∀ k : κ,
          pBar k * (νStar * Real.exp ((c k - μStar) / νStar - 1)) = νStar * pStar k := by
        intro k
        have harg : (c k - μStar) / νStar - 1 =
            βStar * (c k - M) - Real.log (tiltPartition pBar c M βStar) := by
          simp only [μStar, νStar]
          field_simp [hβStar_pos.ne']
          ring
        rw [harg, Real.exp_sub, Real.exp_log (tiltPartition_pos hpBar c βStar)]
        simp only [pStar, tiltDist]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, (tiltDist_mem_simplex hpBar c βStar).2, mul_one]
    rw [hpersp_sum]
    simp only [μStar]
    ring
  rw [hsum_c, hdual]

/-- **Global primal-dual attainment on the perspective closure**: for every simplex distribution
`pBar : κ → ℝ` and every `0 < ρ`, there exist `pStar ∈ discreteKLBall pBar ρ`, `μStar : ℝ`, and
`0 ≤ νStar` (satisfying `c k ≤ μStar` for all `k` with `0 < pBar k` when `νStar = 0`) such that
`∑ k, pStar k * c k = klDualObj pBar ρ c μStar νStar`. -/
theorem exists_klDualObj_closure_eq_of_pos {κ : Type*} [Fintype κ]
    {pBar : κ → ℝ} (hpBar : (∀ k, 0 ≤ pBar k) ∧ ∑ k, pBar k = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (c : κ → ℝ) :
    ∃ (pStar : κ → ℝ) (μStar νStar : ℝ),
      pStar ∈ discreteKLBall pBar ρ ∧ 0 ≤ νStar ∧
        (νStar = 0 → ∀ k, 0 < pBar k → c k ≤ μStar) ∧
        ∑ k, pStar k * c k = klDualObj pBar ρ c μStar νStar := by
  classical
  set S := Finset.univ.filter (fun k ↦ 0 < pBar k)
  have hS : S.Nonempty := support_nonempty_of_mem_simplex hpBar
  set M := S.sup' hS c
  set pMax := ∑ k with c k = M, pBar k
  by_cases hρ_lt : ρ < -Real.log pMax
  · obtain ⟨pStar, μStar, νStar, hpStar, hνStar, heq⟩ :=
      exists_klDualObj_eq_of_lt_maxRadius hpBar hρ c hS hρ_lt
    exact ⟨pStar, μStar, νStar, hpStar, hνStar.le, fun h0 ↦ (hνStar.ne' h0).elim, heq⟩
  · obtain ⟨k₀, hk₀S, hk₀M⟩ := Finset.exists_mem_eq_sup' hS c
    have hk₀_pos : 0 < pBar k₀ := (Finset.mem_filter.1 hk₀S).2
    have hpMax_pos : 0 < pMax :=
      lt_of_lt_of_le hk₀_pos (Finset.single_le_sum (fun k _ ↦ hpBar.1 k)
        (Finset.mem_filter.2 ⟨Finset.mem_univ k₀, hk₀M.symm⟩))
    set pStar : κ → ℝ := fun k ↦ if c k = M then pBar k / pMax else 0
    have hpStar_simp : pStar ∈ {p : κ → ℝ | (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1} := by
      refine ⟨fun k ↦ by dsimp [pStar]; split_ifs <;> [exact div_nonneg (hpBar.1 k) hpMax_pos.le;
        exact le_rfl], ?_⟩
      simp only [pStar, ← Finset.sum_filter, ← Finset.sum_div]
      exact div_self hpMax_pos.ne'
    have hpStar_kl : InformationTheory.discreteKLDiv pStar pBar ≤ ρ := by
      rw [InformationTheory.discreteKLDiv_eq_sum]
      have hsum : ∑ k, pStar k * Real.log (pStar k / pBar k) = -Real.log pMax := by
        have hterm : ∀ k : κ,
            pStar k * Real.log (pStar k / pBar k) =
              if c k = M then (pBar k / pMax) * (-Real.log pMax) else 0 := by
          intro k
          dsimp [pStar]
          split_ifs with hck
          · by_cases hk0 : pBar k = 0
            · simp [hk0]
            · have hdiv : pBar k / pMax / pBar k = pMax⁻¹ := by field_simp [hk0, hpMax_pos.ne']
              rw [hdiv, Real.log_inv]
          · simp
        simp_rw [hterm]
        rw [← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_div,
          div_self hpMax_pos.ne', one_mul]
      rw [hsum]
      exact not_lt.1 hρ_lt
    refine ⟨pStar, M, 0, ⟨hpStar_simp, fun k hk ↦ by dsimp [pStar]; split_ifs <;> simp [hk],
      hpStar_kl⟩, le_rfl,
      fun _ k hk ↦ Finset.le_sup' c (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩), ?_⟩
    rw [klDualObj_def]
    simp only [mul_zero, add_zero, expPerspective_zero, Finset.sum_const_zero]
    have hsum_c : ∑ k, pStar k * c k = M := by
      have hterm : ∀ k : κ, pStar k * c k = if c k = M then (pBar k / pMax) * M else 0 := by
        intro k
        dsimp [pStar]
        split_ifs with hck
        · rw [hck]
        · simp
      simp_rw [hterm]
      rw [← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_div,
        div_self hpMax_pos.ne', one_mul]
    exact hsum_c

private lemma exp_sub_one_sub_le_two_sq {t : ℝ} (ht : t ≤ 1 / 2) :
    Real.exp t - 1 - t ≤ 2 * t ^ 2 := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : Real.exp t * (1 - t) ≤ 1 := by
    have hle : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    calc Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
      _ = Real.exp (t + -t) := (Real.exp_add t (-t)).symm
      _ = 1 := by simp
  have h3 : 1 ≤ (1 + t + 2 * t ^ 2) * (1 - t) := by
    have hid : (1 + t + 2 * t ^ 2) * (1 - t) = 1 + t ^ 2 * (1 - 2 * t) := by ring
    rw [hid]
    have : 0 ≤ 1 - 2 * t := by linarith
    nlinarith [sq_nonneg t]
  have h4 : Real.exp t ≤ 1 + t + 2 * t ^ 2 :=
    le_of_mul_le_mul_right (h2.trans h3) h1
  linarith

/-- **Zero-duality-gap minimax identity**: for every simplex distribution `pBar : κ → ℝ`, every
`0 ≤ ρ`, and every `c : κ → ℝ`, the primal worst-case expectation over `discreteKLBall pBar ρ`
equals the infimum of `klDualObj pBar ρ c μ ν` over `μ : ℝ` and `0 < ν`. -/
theorem klDualObj_sInf_eq_sSup {κ : Type*} [Fintype κ]
    {pBar : κ → ℝ} (hpBar : (∀ k, 0 ≤ pBar k) ∧ ∑ k, pBar k = 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (c : κ → ℝ) :
    sSup ((fun p ↦ ∑ k, p k * c k) '' discreteKLBall pBar ρ) =
      sInf {val | ∃ (μ ν : ℝ), 0 < ν ∧ klDualObj pBar ρ c μ ν = val} := by
  set P := (fun p ↦ ∑ k, p k * c k) '' discreteKLBall pBar ρ
  set D := {val | ∃ (μ ν : ℝ), 0 < ν ∧ klDualObj pBar ρ c μ ν = val}
  have hP_ne : P.Nonempty := (nonempty_discreteKLBall hpBar hρ).image _
  have hD_ne : D.Nonempty := ⟨klDualObj pBar ρ c 0 1, 0, 1, zero_lt_one, rfl⟩
  have hPD : ∀ x ∈ P, ∀ y ∈ D, x ≤ y := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨μ, ν, hν, rfl⟩
    exact sum_mul_le_klDualObj hpBar hp c μ hν
  refine le_antisymm (csSup_le hP_ne fun x hx ↦ le_csInf hD_ne fun y hy ↦ hPD x hx y hy) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  suffices h : ∃ (p : κ → ℝ) (μ ν : ℝ),
      p ∈ discreteKLBall pBar ρ ∧ 0 < ν ∧ klDualObj pBar ρ c μ ν ≤ (∑ k, p k * c k) + ε by
    obtain ⟨p, μ, ν, hp, hν, hle⟩ := h
    obtain ⟨y₀, hy₀⟩ := hD_ne
    obtain ⟨x₀, hx₀⟩ := hP_ne
    have hD_bdd : BddBelow D := ⟨x₀, fun y hy ↦ hPD x₀ hx₀ y hy⟩
    have hP_bdd : BddAbove P := ⟨y₀, fun x hx ↦ hPD x hx y₀ hy₀⟩
    calc sInf D ≤ klDualObj pBar ρ c μ ν := csInf_le hD_bdd ⟨μ, ν, hν, rfl⟩
      _ ≤ (∑ k, p k * c k) + ε := hle
      _ ≤ sSup P + ε := add_le_add_left (le_csSup hP_bdd ⟨p, hp, rfl⟩) ε
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · have hκ_ne : Nonempty κ := by
      by_contra hκ_empty
      have h_emp : IsEmpty κ := not_nonempty_iff.1 hκ_empty
      have h0 : ∑ k : κ, pBar k = 0 := Finset.sum_eq_zero fun k _ ↦ IsEmpty.elim h_emp k
      linarith [hpBar.2]
    set cbar := ∑ k, pBar k * c k
    set d : κ → ℝ := fun k ↦ c k - cbar
    have hd_mean : ∑ k, pBar k * d k = 0 := by
      simp_rw [d, mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hpBar.2, one_mul, sub_self]
    set Md := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |d k|)
    have hMd_nn : 0 ≤ Md :=
      le_trans (abs_nonneg _)
        (Finset.le_sup' (fun k ↦ |d k|) (Finset.mem_univ (Classical.arbitrary κ)))
    set B := ∑ k, pBar k * (2 * (d k) ^ 2)
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ by positivity [hpBar.1 k]
    set ν := max (2 * Md + 1) ((B + 1) / ε)
    have hν_pos : 0 < ν := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hν_ge1 : 2 * Md + 1 ≤ ν := le_max_left _ _
    have hν_ge2 : (B + 1) / ε ≤ ν := le_max_right _ _
    set μ := cbar - ν
    refine ⟨pBar, μ, ν, self_mem_discreteKLBall hpBar le_rfl, hν_pos, ?_⟩
    rw [klDualObj_of_pos pBar 0 c μ hν_pos]
    have harg : ∀ k : κ, (c k - μ) / ν - 1 = d k / ν := by
      intro k
      simp only [μ, d]
      field_simp [hν_pos.ne']
      ring
    simp_rw [harg]
    have hquad : ∑ k, pBar k * (ν * Real.exp (d k / ν)) ≤
        ν + B / ν := by
      have hterm : ∀ k : κ,
          pBar k * (ν * Real.exp (d k / ν)) ≤
            pBar k * ν + pBar k * (d k) + (pBar k * (2 * (d k) ^ 2)) / ν := by
        intro k
        have hdk_le : d k / ν ≤ 1 / 2 := by
          have habs : d k ≤ Md := (le_abs_self (d k)).trans
            (Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ k))
          rw [div_le_div_iff₀ hν_pos (by norm_num)]
          linarith
        have hexp_le := exp_sub_one_sub_le_two_sq hdk_le
        have hmul := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (hpBar.1 k) hν_pos.le)
        have hlhs : pBar k * ν * (Real.exp (d k / ν) - 1 - d k / ν) =
            pBar k * (ν * Real.exp (d k / ν)) - pBar k * ν - pBar k * d k := by
          field_simp [hν_pos.ne']
        have hrhs : pBar k * ν * (2 * (d k / ν) ^ 2) = (pBar k * (2 * (d k) ^ 2)) / ν := by
          field_simp [hν_pos.ne']
        linarith
      calc ∑ k, pBar k * (ν * Real.exp (d k / ν))
          ≤ ∑ k, (pBar k * ν + pBar k * d k + (pBar k * (2 * (d k) ^ 2)) / ν) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (∑ k, pBar k) * ν + (∑ k, pBar k * d k) +
              (∑ k, pBar k * (2 * (d k) ^ 2)) / ν := by
            simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
        _ = ν + B / ν := by rw [hpBar.2, one_mul, hd_mean, add_zero]
    have hB_le : B / ν ≤ ε := by
      rw [div_le_iff₀ hν_pos]
      have hmul : B + 1 ≤ ν * ε := (div_le_iff₀ hε).1 hν_ge2
      linarith
    simp only [μ, cbar, zero_mul, add_zero] at hquad ⊢
    linarith
  · obtain ⟨pStar, μStar, νStar, hpStar, hνStar_nn, hzero, heq⟩ :=
      exists_klDualObj_closure_eq_of_pos hpBar hρ_pos c
    rcases eq_or_lt_of_le hνStar_nn with hν0 | hνStar_pos
    · have hM : ∑ k, pStar k * c k = μStar := by
        rw [heq, ← hν0, klDualObj_def]
        simp
      have hle_μ : ∀ k, 0 < pBar k → c k ≤ μStar := hzero hν0.symm
      set ν := ε / (ρ + 1)
      have hν_pos : 0 < ν := by positivity
      refine ⟨pStar, μStar, ν, hpStar, hν_pos, ?_⟩
      rw [klDualObj_of_pos pBar ρ c μStar hν_pos]
      have hsum_le : ∑ k, pBar k * (ν * Real.exp ((c k - μStar) / ν - 1)) ≤ ν := by
        calc ∑ k, pBar k * (ν * Real.exp ((c k - μStar) / ν - 1))
            ≤ ∑ k, pBar k * ν := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              by_cases hk0 : pBar k = 0
              · simp [hk0]
              · have hk_pos : 0 < pBar k := lt_of_le_of_ne (hpBar.1 k) (Ne.symm hk0)
                have hexp_le : Real.exp ((c k - μStar) / ν - 1) ≤ 1 := by
                  rw [Real.exp_le_one_iff]
                  have : (c k - μStar) / ν ≤ 0 := div_nonpos_of_nonpos_of_nonneg
                    (sub_nonpos.2 (hle_μ k hk_pos)) hν_pos.le
                  linarith
                calc pBar k * (ν * Real.exp ((c k - μStar) / ν - 1))
                    ≤ pBar k * (ν * 1) := by gcongr
                  _ = pBar k * ν := by ring
          _ = (∑ k, pBar k) * ν := (Finset.sum_mul _ _ _).symm
          _ = ν := by rw [hpBar.2, one_mul]
      have hρν : ρ * ν + ν = ε := by
        simp only [ν]
        field_simp [(by linarith : ρ + 1 ≠ 0)]
      linarith
    · exact ⟨pStar, μStar, νStar, hpStar, hνStar_pos, by linarith⟩

end KLDuality

end Optimization

end
