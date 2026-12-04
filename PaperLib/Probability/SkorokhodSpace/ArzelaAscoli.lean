module

public import PaperLib.Probability.SkorokhodSpace.SeparableMetric

import Mathlib.MeasureTheory.Measure.Tight

/-!
# Horizon-Truncated Skorokhod Moduli and Arzelà–Ascoli Compactness on `SkorokhodSpace E`

This module develops horizon-truncated Skorokhod moduli and the Arzelà–Ascoli compactness and
Prokhorov tightness criteria on `ProbabilityTheory.SkorokhodSpace E` ($D([0, \infty), E)$) under
standard Lean axioms:

1. **Horizon-$T$ Skorokhod moduli**: defines `skorokhodModulus3At` and `skorokhodStepModulusAt`
   on $[0, T]$, establishes `skorokhodStepModulusAt_le_of_skorokhodModulus3At`, and proves its
   interior-horizon variant `exists_horizon_skorokhodStepModulusAt_le_of_skorokhodModulus3At`.
2. **Arzelà–Ascoli compactness and Prokhorov tightness criteria**: proves
   `isCompact_closure_of_compact_eval_and_exists_stepModulus`,
   `isCompact_closure_of_compact_eval_and_stepModulus`,
   `isCompact_of_compact_eval_and_stepModulus`, and
   `isTightMeasureSet_of_compact_eval_and_exists_stepModulus` for any metric space `E`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Uniformity

namespace ProbabilityTheory.SkorokhodSpace

/-! ### 1. Horizon-$T$ Skorokhod Moduli on $D([0, \infty), E)$ -/

section HorizonModuli

variable {E : Type*} [PseudoMetricSpace E]

/-- Billingsley's horizon-$T$ three-point modulus of continuity on $D([0, \infty), E)$:
$w''_T(x, \delta) = \sup \{ \min(d(x(t), x(t_1)), d(x(t_2), x(t))) \mid
0 \le t_1 \le t \le t_2 \le T,\; t_2 - t_1 \le \delta \}$. -/
@[expose] noncomputable def skorokhodModulus3At (x : SkorokhodSpace E) (T : ℝ≥0) (δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t₁ t t₂ : ℝ≥0, t₁ ≤ t ∧ t ≤ t₂ ∧ t₂ ≤ T ∧
    (t₂ : ℝ) - (t₁ : ℝ) ≤ δ ∧ r = min (dist (x t) (x t₁)) (dist (x t₂) (x t))}

/-- Definitional unfolding of `skorokhodModulus3At`. -/
lemma skorokhodModulus3At_def (x : SkorokhodSpace E) (T : ℝ≥0) (δ : ℝ) :
    skorokhodModulus3At x T δ =
      sSup {r : ℝ | ∃ t₁ t t₂ : ℝ≥0, t₁ ≤ t ∧ t ≤ t₂ ∧ t₂ ≤ T ∧
        (t₂ : ℝ) - (t₁ : ℝ) ≤ δ ∧ r = min (dist (x t) (x t₁)) (dist (x t₂) (x t))} := rfl

private lemma bddAbove_skorokhodModulus3AtSet (x : SkorokhodSpace E) (T : ℝ≥0) (δ : ℝ) :
    BddAbove {r : ℝ | ∃ t₁ t t₂ : ℝ≥0, t₁ ≤ t ∧ t ≤ t₂ ∧ t₂ ≤ T ∧
      (t₂ : ℝ) - (t₁ : ℝ) ≤ δ ∧ r = min (dist (x t) (x t₁)) (dist (x t₂) (x t))} := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (x 0)).mp (isBounded_image_Iic x T)
  refine ⟨2 * R, ?_⟩
  rintro _ ⟨t₁, t, t₂, ht₁, ht₂, ht₂T, _, rfl⟩
  have h1 : dist (x t) (x 0) ≤ R := Metric.mem_closedBall.mp (hR ⟨t, ht₂.trans ht₂T, rfl⟩)
  have h2 : dist (x t₁) (x 0) ≤ R :=
    Metric.mem_closedBall.mp (hR ⟨t₁, ht₁.trans (ht₂.trans ht₂T), rfl⟩)
  linarith [min_le_left (dist (x t) (x t₁)) (dist (x t₂) (x t)),
    dist_triangle_right (x t) (x t₁) (x 0)]

/-- Every admissible three-point increment minimum on $[0, T]$ with span at most $\delta$ is bounded
above by `skorokhodModulus3At x T δ`. -/
lemma min_dist_le_skorokhodModulus3At (x : SkorokhodSpace E) {T : ℝ≥0} {δ : ℝ}
    {t₁ t t₂ : ℝ≥0} (h1 : t₁ ≤ t) (h2 : t ≤ t₂) (hT : t₂ ≤ T)
    (hδ : (t₂ : ℝ) - (t₁ : ℝ) ≤ δ) :
    min (dist (x t) (x t₁)) (dist (x t₂) (x t)) ≤ skorokhodModulus3At x T δ :=
  le_csSup (bddAbove_skorokhodModulus3AtSet x T δ) ⟨t₁, t, t₂, h1, h2, hT, hδ, rfl⟩

/-- The horizon-$T$ three-point modulus `skorokhodModulus3At x T δ` is non-negative. -/
lemma skorokhodModulus3At_nonneg (x : SkorokhodSpace E) (T : ℝ≥0) (δ : ℝ) :
    0 ≤ skorokhodModulus3At x T δ := by
  by_cases hδ : 0 ≤ δ
  · simpa using min_dist_le_skorokhodModulus3At x (t₁ := 0) (t := 0) (t₂ := 0)
      le_rfl le_rfl bot_le (by simpa using hδ)
  · rw [skorokhodModulus3At_def, show {r : ℝ | ∃ t₁ t t₂ : ℝ≥0, t₁ ≤ t ∧ t ≤ t₂ ∧ t₂ ≤ T ∧
        (t₂ : ℝ) - (t₁ : ℝ) ≤ δ ∧ r = min (dist (x t) (x t₁)) (dist (x t₂) (x t))} = ∅ by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t₁ t t₂ h1 h2 _ hle _; linarith [NNReal.coe_le_coe.mpr (h1.trans h2)],
      Real.sSup_empty]

/-- Upper-bound introduction rule for `skorokhodModulus3At`. -/
lemma skorokhodModulus3At_le {x : SkorokhodSpace E} {T : ℝ≥0} {δ c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t₁ t t₂ : ℝ≥0, t₁ ≤ t → t ≤ t₂ → t₂ ≤ T → (t₂ : ℝ) - (t₁ : ℝ) ≤ δ →
      min (dist (x t) (x t₁)) (dist (x t₂) (x t)) ≤ c) :
    skorokhodModulus3At x T δ ≤ c :=
  Real.sSup_le (by rintro _ ⟨t₁, t, t₂, h1, h2, hT, hδ, rfl⟩; exact h t₁ t t₂ h1 h2 hT hδ) hc

/-- Monotonicity of `skorokhodModulus3At` in the mesh parameter $\delta$. -/
lemma skorokhodModulus3At_mono_delta (x : SkorokhodSpace E) (T : ℝ≥0) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) :
    skorokhodModulus3At x T δ₁ ≤ skorokhodModulus3At x T δ₂ :=
  skorokhodModulus3At_le (skorokhodModulus3At_nonneg x T δ₂) fun _ _ _ h1 h2 hT hle ↦
    min_dist_le_skorokhodModulus3At x h1 h2 hT (hle.trans hδ)

/-- Monotonicity of `skorokhodModulus3At` in the time horizon $T$. -/
lemma skorokhodModulus3At_mono_horizon (x : SkorokhodSpace E) {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂)
    (δ : ℝ) :
    skorokhodModulus3At x T₁ δ ≤ skorokhodModulus3At x T₂ δ :=
  skorokhodModulus3At_le (skorokhodModulus3At_nonneg x T₂ δ) fun _ _ _ h1 h2 ht₂ hle ↦
    min_dist_le_skorokhodModulus3At x h1 h2 (ht₂.trans hT) hle

@[simp]
lemma skorokhodModulus3At_const (c : E) (T : ℝ≥0) (δ : ℝ) :
    skorokhodModulus3At (const c) T δ = 0 :=
  le_antisymm (skorokhodModulus3At_le le_rfl fun _ _ _ _ _ _ _ ↦ by simp)
    (skorokhodModulus3At_nonneg _ T δ)

/-- Billingsley's horizon-$T$ $\delta$-sparse step-partition modulus on $D([0, \infty), E)$:
for $0 < T$ and $\delta < T$,
$w'_T(x, \delta) = \inf \{ c \ge 0 \mid \exists\text{ }\delta\text{-sparse partition }
0 = s_0 < s_1 < \dots < s_{k+1} = T \text{ with } \mathrm{osc}_{[s_j, s_{j+1})}(x) \le c \}$,
and otherwise it saturates at $\sup_{u, v < T} d(x(u), x(v))$. -/
@[expose] noncomputable def skorokhodStepModulusAt (x : SkorokhodSpace E) (T : ℝ≥0)
    (δ : ℝ) : ℝ :=
  if 0 < T ∧ δ < (T : ℝ) then
    sInf {c : ℝ | 0 ≤ c ∧ ∃ (k : ℕ) (s : Fin (k + 2) → ℝ≥0),
      s 0 = 0 ∧ s (Fin.last (k + 1)) = T ∧ StrictMono s ∧
      (∀ j : Fin (k + 1), δ < (s j.succ : ℝ) - (s j.castSucc : ℝ)) ∧
      ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
        s j.castSucc ≤ u → u < s j.succ → s j.castSucc ≤ v → v < s j.succ →
          dist (x u) (x v) ≤ c}
  else sSup {r : ℝ | ∃ u v : ℝ≥0, u < T ∧ v < T ∧ r = dist (x u) (x v)}

/-- Definitional unfolding of `skorokhodStepModulusAt`. -/
lemma skorokhodStepModulusAt_def (x : SkorokhodSpace E) (T : ℝ≥0) (δ : ℝ) :
    skorokhodStepModulusAt x T δ =
      if 0 < T ∧ δ < (T : ℝ) then
        sInf {c : ℝ | 0 ≤ c ∧ ∃ (k : ℕ) (s : Fin (k + 2) → ℝ≥0),
          s 0 = 0 ∧ s (Fin.last (k + 1)) = T ∧ StrictMono s ∧
          (∀ j : Fin (k + 1), δ < (s j.succ : ℝ) - (s j.castSucc : ℝ)) ∧
          ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
            s j.castSucc ≤ u → u < s j.succ → s j.castSucc ≤ v → v < s j.succ →
              dist (x u) (x v) ≤ c}
      else sSup {r : ℝ | ∃ u v : ℝ≥0, u < T ∧ v < T ∧ r = dist (x u) (x v)} := rfl

private lemma bddAbove_oscIcoAt (x : SkorokhodSpace E) (T : ℝ≥0) :
    BddAbove {r : ℝ | ∃ u v : ℝ≥0, u < T ∧ v < T ∧ r = dist (x u) (x v)} := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (x 0)).mp (isBounded_image_Iic x T)
  refine ⟨2 * R, ?_⟩; rintro _ ⟨u, v, hu, hv, rfl⟩
  have h1 : dist (x u) (x 0) ≤ R := Metric.mem_closedBall.mp (hR ⟨u, hu.le, rfl⟩)
  have h2 : dist (x v) (x 0) ≤ R := Metric.mem_closedBall.mp (hR ⟨v, hv.le, rfl⟩)
  linarith [dist_triangle_right (x u) (x v) (x 0)]

private lemma skorokhodStepModulusAtSet_nonempty (x : SkorokhodSpace E) {T : ℝ≥0} (hT : 0 < T)
    {δ : ℝ} (hδ : δ < (T : ℝ)) :
    {c : ℝ | 0 ≤ c ∧ ∃ (k : ℕ) (s : Fin (k + 2) → ℝ≥0),
      s 0 = 0 ∧ s (Fin.last (k + 1)) = T ∧ StrictMono s ∧
      (∀ j : Fin (k + 1), δ < (s j.succ : ℝ) - (s j.castSucc : ℝ)) ∧
      ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
        s j.castSucc ≤ u → u < s j.succ → s j.castSucc ≤ v → v < s j.succ →
          dist (x u) (x v) ≤ c}.Nonempty := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (x 0)).mp (isBounded_image_Iic x T)
  have hR0 : 0 ≤ R :=
    dist_nonneg.trans (Metric.mem_closedBall.mp (hR ⟨0, (by simp : (0 : ℝ≥0) ∈ Iic T), rfl⟩))
  refine ⟨2 * R, by linarith, 0, ![0, T], rfl, rfl,
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j; exact hT,
    fun j ↦ by fin_cases j; simpa using hδ, fun j u v _ hu2 _ hv2 ↦ ?_⟩
  fin_cases j
  have h1 : dist (x u) (x 0) ≤ R := Metric.mem_closedBall.mp (hR ⟨u, by simpa using hu2.le, rfl⟩)
  have h2 : dist (x v) (x 0) ≤ R := Metric.mem_closedBall.mp (hR ⟨v, by simpa using hv2.le, rfl⟩)
  linarith [dist_triangle_right (x u) (x v) (x 0)]

/-- The horizon-$T$ step-partition modulus `skorokhodStepModulusAt x T δ` is non-negative. -/
lemma skorokhodStepModulusAt_nonneg (x : SkorokhodSpace E) (T : ℝ≥0) (δ : ℝ) :
    0 ≤ skorokhodStepModulusAt x T δ := by
  rw [skorokhodStepModulusAt_def]; split_ifs
  · exact Real.sInf_nonneg fun _ hc ↦ hc.1
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with rfl | hT
    · rw [show {r : ℝ | ∃ u v : ℝ≥0, u < 0 ∧ v < 0 ∧ r = dist (x u) (x v)} = ∅ by
        ext r; simp, Real.sSup_empty]
    · exact le_csSup (bddAbove_oscIcoAt x T) ⟨0, 0, hT, hT, by simp⟩

/-- Upper-bound introduction rule for `skorokhodStepModulusAt` from an explicit $\delta$-sparse
partition of $[0, T]$. -/
lemma skorokhodStepModulusAt_le_of_partition {x : SkorokhodSpace E} {T : ℝ≥0} {δ c : ℝ}
    (hc : 0 ≤ c) {k : ℕ} {s : Fin (k + 2) → ℝ≥0}
    (hs0 : s 0 = 0) (hsT : s (Fin.last (k + 1)) = T) (hs : StrictMono s)
    (hgap : ∀ j : Fin (k + 1), δ < (s j.succ : ℝ) - (s j.castSucc : ℝ))
    (hosc : ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
      s j.castSucc ≤ u → u < s j.succ → s j.castSucc ≤ v → v < s j.succ → dist (x u) (x v) ≤ c) :
    skorokhodStepModulusAt x T δ ≤ c := by
  have hT : 0 < T := hs0 ▸ hsT ▸ hs (Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero (Fin.last k)))
  have hδ : δ < (T : ℝ) := by
    have h0 : (0 : ℝ) ≤ (s (0 : Fin (k + 1)).castSucc : ℝ) := NNReal.coe_nonneg _
    have h1 : (s (0 : Fin (k + 1)).succ : ℝ) ≤ (T : ℝ) :=
      hsT ▸ NNReal.coe_le_coe.mpr (hs.monotone (Fin.le_last _))
    linarith [hgap 0]
  rw [skorokhodStepModulusAt_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hT, hδ⟩).elim]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hc, k, s, hs0, hsT, hs, hgap, hosc⟩

/-- Extracting a $\delta$-sparse partition of $[0, T]$ with subinterval oscillation strictly below
$\varepsilon$ whenever `skorokhodStepModulusAt x T δ < ε`. -/
lemma exists_partition_of_skorokhodStepModulusAt_lt {x : SkorokhodSpace E} {T : ℝ≥0}
    (hT : 0 < T) {δ ε : ℝ} (hδ : δ < (T : ℝ)) (h : skorokhodStepModulusAt x T δ < ε) :
    ∃ (k : ℕ) (s : Fin (k + 2) → ℝ≥0),
      s 0 = 0 ∧ s (Fin.last (k + 1)) = T ∧ StrictMono s ∧
      (∀ j : Fin (k + 1), δ < (s j.succ : ℝ) - (s j.castSucc : ℝ)) ∧
      ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
        s j.castSucc ≤ u → u < s j.succ → s j.castSucc ≤ v → v < s j.succ →
          dist (x u) (x v) < ε := by
  rw [skorokhodStepModulusAt_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hT, hδ⟩).elim] at h
  rcases exists_lt_of_csInf_lt (skorokhodStepModulusAtSet_nonempty x hT hδ) h with
    ⟨c, ⟨_, k, s, hs0, hsT, hs, hgap, hosc⟩, hcε⟩
  exact ⟨k, s, hs0, hsT, hs, hgap, fun j u v hu1 hu2 hv1 hv2 ↦
    (hosc j u v hu1 hu2 hv1 hv2).trans_lt hcε⟩

/-- Monotonicity of `skorokhodStepModulusAt` in the mesh parameter $\delta$. -/
lemma skorokhodStepModulusAt_mono_delta (x : SkorokhodSpace E) (T : ℝ≥0) {δ₁ δ₂ : ℝ}
    (h12 : δ₁ ≤ δ₂) :
    skorokhodStepModulusAt x T δ₁ ≤ skorokhodStepModulusAt x T δ₂ := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with rfl | hT
  · simp [skorokhodStepModulusAt_def]
  · by_cases hδ₂ : δ₂ < (T : ℝ)
    · have hδ₁ : δ₁ < (T : ℝ) := h12.trans_lt hδ₂
      simp only [skorokhodStepModulusAt_def, hT, hδ₁, hδ₂, and_self, ↓reduceIte]
      refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ (skorokhodStepModulusAtSet_nonempty x hT hδ₂) ?_
      rintro c ⟨hc, k, s, hs0, hsT, hs, hgap, hosc⟩
      exact ⟨hc, k, s, hs0, hsT, hs, fun j ↦ h12.trans_lt (hgap j), hosc⟩
    · by_cases hδ₁ : δ₁ < (T : ℝ)
      · rw [show skorokhodStepModulusAt x T δ₂ =
          sSup {r : ℝ | ∃ u v : ℝ≥0, u < T ∧ v < T ∧ r = dist (x u) (x v)} by
          simp only [skorokhodStepModulusAt_def, hδ₂, and_false, ↓reduceIte]]
        exact skorokhodStepModulusAt_le_of_partition (k := 0) (s := ![0, T])
          (le_csSup (bddAbove_oscIcoAt x T) ⟨0, 0, hT, hT, by simp⟩)
          rfl rfl (Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j; exact hT)
          (fun j ↦ by fin_cases j; simpa using hδ₁)
          (fun j u v _ hu2 _ hv2 ↦ by
            fin_cases j; exact le_csSup (bddAbove_oscIcoAt x T) ⟨u, v, hu2, hv2, rfl⟩)
      · simp only [skorokhodStepModulusAt_def, hδ₁, hδ₂, and_false, ↓reduceIte, le_rfl]

@[simp]
lemma skorokhodStepModulusAt_const (c : E) (T : ℝ≥0) (δ : ℝ) :
    skorokhodStepModulusAt (const c) T δ = 0 := by
  refine le_antisymm ?_ (skorokhodStepModulusAt_nonneg _ T δ)
  by_cases hcond : 0 < T ∧ δ < (T : ℝ)
  · exact skorokhodStepModulusAt_le_of_partition (k := 0) (s := ![0, T]) le_rfl rfl rfl
      (Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j; exact hcond.1)
      (fun j ↦ by fin_cases j; simpa using hcond.2) (fun _ _ _ _ _ _ _ ↦ by simp)
  · rw [skorokhodStepModulusAt_def, ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]
    exact Real.sSup_le (by rintro _ ⟨_, _, _, _, rfl⟩; simp) le_rfl

private lemma exists_split_of_skorokhodModulus3At (x : SkorokhodSpace E) {T : ℝ≥0} {η M : ℝ}
    (hM : 0 ≤ M) (hw3 : skorokhodModulus3At x T η ≤ M) {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    (hlen : (b : ℝ) - (a : ℝ) ≤ η) :
    ∃ tStar : ℝ≥0, a ≤ tStar ∧ tStar ≤ b ∧
      (∀ u : ℝ≥0, a ≤ u → u < tStar → dist (x u) (x a) ≤ M) ∧
      (∀ u v : ℝ≥0, tStar ≤ u → u ≤ b → tStar ≤ v → v ≤ b → dist (x u) (x v) ≤ 2 * M) := by
  let S : Set ℝ :=
    {z : ℝ | ∃ t : ℝ≥0, a ≤ t ∧ t ≤ b ∧ (t : ℝ) = z ∧ M < dist (x t) (x a)}
  by_cases hS : S.Nonempty
  · have hS_bdd : BddBelow S :=
      ⟨(a : ℝ), by rintro _ ⟨t, hat, _, rfl, _⟩; exact NNReal.coe_le_coe.mpr hat⟩
    let zStar : ℝ := sInf S
    have ha_le : (a : ℝ) ≤ zStar :=
      le_csInf hS (by rintro _ ⟨t, hat, _, rfl, _⟩; exact NNReal.coe_le_coe.mpr hat)
    have hle_b : zStar ≤ (b : ℝ) := by
      rcases hS with ⟨_, t, _, htb, rfl, _⟩
      exact (csInf_le hS_bdd ⟨t, ‹_›, htb, rfl, ‹_›⟩).trans (NNReal.coe_le_coe.mpr htb)
    let tStar : ℝ≥0 := ⟨zStar, (NNReal.coe_nonneg a).trans ha_le⟩
    have hleft : ∀ u : ℝ≥0, a ≤ u → u < tStar → dist (x u) (x a) ≤ M := fun u hau hut ↦ by
      by_contra! hgt
      exact not_lt_of_ge (csInf_le hS_bdd ⟨u, hau, hut.le.trans hle_b, rfl, hgt⟩) hut
    have huv_le : ∀ p q : ℝ≥0, tStar < p → p ≤ q → q ≤ b → dist (x p) (x q) ≤ 2 * M := by
      intro p q htp hpq hqb
      rcases exists_lt_of_csInf_lt hS (show zStar < (p : ℝ) from htp) with
        ⟨_, ⟨s, has, _, rfl, hsM⟩, hsp⟩
      have hsp' : s ≤ p := NNReal.coe_le_coe.mp (le_of_lt (show (s : ℝ) < (p : ℝ) from hsp))
      have hmp := (min_dist_le_skorokhodModulus3At x has hsp' (hpq.trans (hqb.trans hbT))
        (by linarith [NNReal.coe_le_coe.mpr (hpq.trans hqb)])).trans hw3
      have hmq := (min_dist_le_skorokhodModulus3At x has (hsp'.trans hpq) (hqb.trans hbT)
        (by linarith [NNReal.coe_le_coe.mpr hqb])).trans hw3
      have hp_le : dist (x p) (x s) ≤ M := by
        rcases min_cases (dist (x s) (x a)) (dist (x p) (x s)) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have hq_le : dist (x q) (x s) ≤ M := by
        rcases min_cases (dist (x s) (x a)) (dist (x q) (x s)) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      linarith [dist_triangle_right (x p) (x q) (x s)]
    have hright_gt : ∀ u v : ℝ≥0,
        tStar < u → u ≤ b → tStar < v → v ≤ b → dist (x u) (x v) ≤ 2 * M :=
      fun u v htu hub htv hvb ↦ (le_total u v).elim (fun h ↦ huv_le u v htu h hvb)
        (fun h ↦ dist_comm (x u) (x v) ▸ huv_le v u htv h hub)
    have hstar_v : ∀ v : ℝ≥0, tStar < v → v ≤ b → dist (x tStar) (x v) ≤ 2 * M := fun v htv hvb ↦ by
      have : (𝓝[>] tStar).NeBot := nhdsGT_neBot_of_exists_gt ⟨v, htv⟩
      refine le_of_tendsto (((x.isRightContinuous tStar).tendsto).dist tendsto_const_nhds) ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds htv)] with u h1 h2
      exact hright_gt u v h1 (h2.le.trans hvb) htv hvb
    refine ⟨tStar, ha_le, hle_b, hleft, fun u v htu hub htv hvb ↦ ?_⟩
    rcases eq_or_lt_of_le htu with rfl | htu' <;> rcases eq_or_lt_of_le htv with rfl | htv'
    · simpa using by linarith
    · exact hstar_v v htv' hvb
    · rw [dist_comm]; exact hstar_v u htu' hub
    · exact hright_gt u v htu' hub htv' hvb
  · exact ⟨b, hab, le_rfl, fun u hau hub ↦ by
      by_contra! hgt; exact hS ⟨(u : ℝ), u, hau, hub.le, rfl, hgt⟩,
      fun u v hu1 hu2 hv1 hv2 ↦ by rw [le_antisymm hu2 hu1, le_antisymm hv2 hv1]; simpa using hM⟩

private lemma step_partition_split (x : SkorokhodSpace E) {T : ℝ≥0} {δ M : ℝ}
    (hδ0 : 0 < δ) (hM : 0 ≤ M) (hw3 : skorokhodModulus3At x T (3 * δ) ≤ M)
    {t₀ r₀ : ℝ≥0} (hrT : r₀ ≤ T) (ht₀T : (t₀ : ℝ) + 4 * δ ≤ (T : ℝ))
    (hr_gap : 3 / 2 * δ ≤ (r₀ : ℝ) - (t₀ : ℝ))
    (hosc : ∀ u v : ℝ≥0, t₀ ≤ u → u < r₀ → t₀ ≤ v → v < r₀ → dist (x u) (x v) ≤ 2 * M) :
    ∃ t₁ r₁ : ℝ≥0,
      t₁ ≤ r₁ ∧ r₁ ≤ T ∧ δ < (t₁ : ℝ) - (t₀ : ℝ) ∧
      ((r₁ = T ∧ δ < (T : ℝ) - (t₁ : ℝ)) ∨ 3 / 2 * δ ≤ (r₁ : ℝ) - (t₁ : ℝ)) ∧
      (∀ u v : ℝ≥0, t₀ ≤ u → u < t₁ → t₀ ≤ v → v < t₁ → dist (x u) (x v) ≤ 4 * M) ∧
      (∀ u v : ℝ≥0, t₁ ≤ u → u < r₁ → t₁ ≤ v → v < r₁ → dist (x u) (x v) ≤ 2 * M) := by
  let a : ℝ≥0 := ⟨(t₀ : ℝ) + 5 / 4 * δ, by linarith [NNReal.coe_nonneg t₀]⟩
  have ha_coe : (a : ℝ) = (t₀ : ℝ) + 5 / 4 * δ := rfl
  let b : ℝ≥0 := ⟨min (T : ℝ) ((a : ℝ) + 3 * δ),
    le_min (NNReal.coe_nonneg T) (by linarith [NNReal.coe_nonneg t₀])⟩
  have ha_le_b : a ≤ b := NNReal.coe_le_coe.mp (le_min
    (by have := NNReal.coe_le_coe.mpr hrT; linarith) (by linarith))
  have hb_le_T : b ≤ T := NNReal.coe_le_coe.mp (min_le_left _ _)
  rcases exists_split_of_skorokhodModulus3At x hM hw3 ha_le_b hb_le_T
    (by change min (T : ℝ) ((a : ℝ) + 3 * δ) - (a : ℝ) ≤ 3 * δ
        linarith [min_le_right (T : ℝ) ((a : ℝ) + 3 * δ)]) with
    ⟨tStar, ha_le, htStar_le_b, hleft, hright⟩
  have ha_lt_r : a < r₀ := NNReal.coe_lt_coe.mp (by linarith)
  by_cases hcase : tStar = T ∨ (a : ℝ) + 3 / 2 * δ ≤ (tStar : ℝ)
  · exact ⟨a, tStar, ha_le, htStar_le_b.trans hb_le_T, by linarith,
      hcase.elim (fun h ↦ Or.inl ⟨h, by linarith⟩) (fun h ↦ Or.inr (by linarith)),
      fun u v hu1 hu2 hv1 hv2 ↦
        (hosc u v hu1 (hu2.trans ha_lt_r) hv1 (hv2.trans ha_lt_r)).trans (by linarith),
      fun u v hu1 hu2 hv1 hv2 ↦ by
        linarith [dist_triangle_right (x u) (x v) (x a), hleft u hu1 hu2, hleft v hv1 hv2]⟩
  · push Not at hcase; rcases hcase with ⟨_, htStar_lt⟩
    refine ⟨tStar, b, htStar_le_b, hb_le_T,
      by have := NNReal.coe_le_coe.mpr ha_le; linarith,
      ?_, fun u v hu1 hu2 hv1 hv2 ↦ ?_,
      fun u v hu1 hu2 hv1 hv2 ↦ hright u v hu1 hu2.le hv1 hv2.le⟩
    · by_cases hbT : b = T
      · exact Or.inl ⟨hbT, by linarith⟩
      · have hb_eq : (b : ℝ) = (a : ℝ) + 3 * δ := min_eq_right (le_of_lt (by
          simpa [b] using lt_of_le_of_ne (min_le_left (T : ℝ) ((a : ℝ) + 3 * δ))
            fun h ↦ hbT (Subtype.ext h)))
        exact Or.inr (by linarith)
    · have ha_ge : t₀ ≤ a := NNReal.coe_le_coe.mp (by linarith)
      have hbnd : ∀ w : ℝ≥0, t₀ ≤ w → w < tStar → dist (x w) (x a) ≤ 2 * M := fun w hw1 hw2 ↦
        if hwa : w < a then hosc w a hw1 (hwa.trans ha_lt_r) ha_ge ha_lt_r
        else (hleft w (not_lt.mp hwa) hw2).trans (by linarith)
      linarith [dist_triangle_right (x u) (x v) (x a), hbnd u hu1 hu2, hbnd v hv1 hv2]

private lemma cons_partition_of_step {x : SkorokhodSpace E} {t₀ t₁ T : ℝ≥0} {δ M : ℝ}
    (hδ0 : 0 < δ) (hgap0 : δ < (t₁ : ℝ) - (t₀ : ℝ))
    (hosc0 : ∀ u v : ℝ≥0, t₀ ≤ u → u < t₁ → t₀ ≤ v → v < t₁ → dist (x u) (x v) ≤ 4 * M)
    {k' : ℕ} {s' : Fin (k' + 2) → ℝ≥0} (hs'0 : s' 0 = t₁) (hs'T : s' (Fin.last (k' + 1)) = T)
    (hs'mono : StrictMono s')
    (hgap' : ∀ j : Fin (k' + 1), δ < (s' j.succ : ℝ) - (s' j.castSucc : ℝ))
    (hosc' : ∀ (j : Fin (k' + 1)) (u v : ℝ≥0),
      s' j.castSucc ≤ u → u < s' j.succ → s' j.castSucc ≤ v → v < s' j.succ →
        dist (x u) (x v) ≤ 4 * M) :
    ∃ (k : ℕ) (s : Fin (k + 2) → ℝ≥0),
      s 0 = t₀ ∧ s (Fin.last (k + 1)) = T ∧ StrictMono s ∧
      (∀ j : Fin (k + 1), δ < (s j.succ : ℝ) - (s j.castSucc : ℝ)) ∧
      ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
        s j.castSucc ≤ u → u < s j.succ → s j.castSucc ≤ v → v < s j.succ →
          dist (x u) (x v) ≤ 4 * M :=
  ⟨k' + 1, Fin.cons t₀ s', rfl, by rw [← Fin.succ_last, Fin.cons_succ]; exact hs'T,
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ Fin.cases
      (by rw [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one, hs'0]
          exact NNReal.coe_lt_coe.mp (by linarith))
      (fun i ↦ by simpa using hs'mono.lt_iff_lt.mpr i.castSucc_lt_succ) j,
    fun j ↦ Fin.cases (by simpa [hs'0] using hgap0) (fun i ↦ by simpa using hgap' i) j,
    fun j ↦ Fin.cases (fun u v hu1 hu2 hv1 hv2 ↦ by
        simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one,
          Fin.cons_one, hs'0] at hu1 hu2 hv1 hv2; exact hosc0 u v hu1 hu2 hv1 hv2)
      (fun i u v hu1 hu2 hv1 hv2 ↦ by
        rw [← Fin.succ_castSucc, Fin.cons_succ] at hu1 hv1; rw [Fin.cons_succ] at hu2 hv2
        exact hosc' i u v hu1 hu2 hv1 hv2) j⟩

private lemma exists_sparse_partition_from_at (x : SkorokhodSpace E) {T : ℝ≥0} {δ M : ℝ}
    (hδ0 : 0 < δ) (hδ4 : 4 * δ < (T : ℝ)) (hM : 0 ≤ M)
    (hw3 : skorokhodModulus3At x T (3 * δ) ≤ M)
    (hT_end : ∀ s : ℝ≥0, (T : ℝ) - 4 * δ ≤ (s : ℝ) → s < T →
      dist (x s) (x ⟨(T : ℝ) - 4 * δ, by linarith⟩) ≤ M) :
    ∀ (n : ℕ) (t₀ r₀ : ℝ≥0),
      t₀ ≤ r₀ → r₀ ≤ T → (T : ℝ) - (t₀ : ℝ) ≤ (n : ℝ) * δ →
      ((r₀ = T ∧ δ < (T : ℝ) - (t₀ : ℝ)) ∨ (3 / 2 * δ ≤ (r₀ : ℝ) - (t₀ : ℝ))) →
      (∀ u v : ℝ≥0, t₀ ≤ u → u < r₀ → t₀ ≤ v → v < r₀ → dist (x u) (x v) ≤ 2 * M) →
      ∃ (k : ℕ) (s : Fin (k + 2) → ℝ≥0),
        s 0 = t₀ ∧ s (Fin.last (k + 1)) = T ∧ StrictMono s ∧
        (∀ j : Fin (k + 1), δ < (s j.succ : ℝ) - (s j.castSucc : ℝ)) ∧
        ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
          s j.castSucc ≤ u → u < s j.succ → s j.castSucc ≤ v → v < s j.succ →
            dist (x u) (x v) ≤ 4 * M := by
  intro n; induction n with
  | zero =>
    intro t₀ r₀ _ hrT hn hr _; have : (T : ℝ) ≤ (t₀ : ℝ) := by simpa using hn
    have hr' : (r₀ : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hrT
    rcases hr with ⟨_, hlt⟩ | hgap <;> linarith
  | succ n ih =>
    intro t₀ r₀ _ hrT hn hr hosc
    by_cases hdone : r₀ = T ∨ (T : ℝ) - 4 * δ ≤ (t₀ : ℝ)
    · have hgap0 : δ < (T : ℝ) - (t₀ : ℝ) := by
        have hr' : (r₀ : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hrT
        rcases hr with ⟨_, hlt⟩ | hgap <;> linarith
      refine ⟨0, ![t₀, T], rfl, rfl,
        Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
          fin_cases j
          simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Matrix.cons_val_zero,
            Fin.succ_zero_eq_one, Matrix.cons_val_one]
          exact NNReal.coe_lt_coe.mp (by linarith),
        fun j ↦ by fin_cases j; simpa using hgap0, fun j u v hu1 hu2 hv1 hv2 ↦ ?_⟩
      fin_cases j; rcases hdone with rfl | ht1
      · exact (hosc u v hu1 hu2 hv1 hv2).trans (by linarith)
      · let b₀ : ℝ≥0 := ⟨(T : ℝ) - 4 * δ, by linarith⟩
        linarith [dist_triangle_right (x u) (x v) (x b₀),
          hT_end u (ht1.trans (NNReal.coe_le_coe.mpr hu1)) hu2,
          hT_end v (ht1.trans (NNReal.coe_le_coe.mpr hv1)) hv2]
    · push Not at hdone
      have hr_gap : 3 / 2 * δ ≤ (r₀ : ℝ) - (t₀ : ℝ) := hr.resolve_left fun h ↦ hdone.1 h.1
      rcases step_partition_split x hδ0 hM hw3 hrT (by linarith) hr_gap hosc with
        ⟨t₁, r₁, htr₁, hr₁T, hgap0, hr₁, hosc0, hosc1⟩
      rcases ih t₁ r₁ htr₁ hr₁T (by push_cast at hn; linarith) hr₁ hosc1 with
        ⟨k', s', hs'0, hs'T, hs'mono, hgap', hosc'⟩
      exact cons_partition_of_step hδ0 hgap0 hosc0 hs'0 hs'T hs'mono hgap' hosc'

/-- **Billingsley's horizon-$T$ modulus comparison**: for $0 < \delta$ with $4\delta < T$ and
$M \ge 0$, if $w''_T(x, 3\delta) \le M$ and the boundary oscillations on $[0, 2\delta)$ and
$[T - 4\delta, T)$ are at most $M$, then $w'_T(x, \delta) \le 4 M$. -/
theorem skorokhodStepModulusAt_le_of_skorokhodModulus3At (x : SkorokhodSpace E) {T : ℝ≥0}
    {δ M : ℝ} (hδ0 : 0 < δ) (hδ4 : 4 * δ < (T : ℝ)) (hM : 0 ≤ M)
    (hw3 : skorokhodModulus3At x T (3 * δ) ≤ M)
    (h0 : ∀ s : ℝ≥0, (s : ℝ) < 2 * δ → dist (x s) (x 0) ≤ M)
    (hT_end : ∀ s : ℝ≥0, (T : ℝ) - 4 * δ ≤ (s : ℝ) → s < T →
      dist (x s) (x ⟨(T : ℝ) - 4 * δ, by linarith⟩) ≤ M) :
    skorokhodStepModulusAt x T δ ≤ 4 * M := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((T : ℝ) / δ)
  let r₀ : ℝ≥0 := ⟨2 * δ, by positivity⟩
  have hr₀T : r₀ ≤ T := NNReal.coe_le_coe.mp (by change 2 * δ ≤ (T : ℝ); linarith)
  rcases exists_sparse_partition_from_at x hδ0 hδ4 hM hw3 hT_end n 0 r₀ bot_le hr₀T
    (by have := (div_lt_iff₀ hδ0).mp hn; change (T : ℝ) - 0 ≤ (n : ℝ) * δ; linarith)
    (Or.inr (by change 3 / 2 * δ ≤ 2 * δ - 0; linarith))
    (fun u v _ hu2 _ hv2 ↦ by linarith [dist_triangle_right (x u) (x v) (x 0), h0 u hu2, h0 v hv2])
    with ⟨k, s, hs0, hsT, hs, hgap, hosc⟩
  exact skorokhodStepModulusAt_le_of_partition (by linarith) hs0 hsT hs hgap hosc

private lemma exists_interior_partition_from_at (x : SkorokhodSpace E) {T₀ : ℝ≥0} {δ M : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hM : 0 ≤ M)
    (hw3 : skorokhodModulus3At x (T₀ + 1) (3 * δ) ≤ M) :
    ∀ (n : ℕ) (t₀ r₀ : ℝ≥0),
      t₀ < T₀ → t₀ ≤ r₀ → r₀ ≤ T₀ + 1 → (T₀ : ℝ) - (t₀ : ℝ) ≤ (n : ℝ) * δ →
      3 / 2 * δ ≤ (r₀ : ℝ) - (t₀ : ℝ) →
      (∀ u v : ℝ≥0, t₀ ≤ u → u < r₀ → t₀ ≤ v → v < r₀ → dist (x u) (x v) ≤ 2 * M) →
      ∃ (T : ℝ≥0) (k : ℕ) (s : Fin (k + 2) → ℝ≥0),
        T₀ ≤ T ∧ T ≤ T₀ + 1 ∧ s 0 = t₀ ∧ s (Fin.last (k + 1)) = T ∧ StrictMono s ∧
        (∀ j : Fin (k + 1), δ < (s j.succ : ℝ) - (s j.castSucc : ℝ)) ∧
        ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
          s j.castSucc ≤ u → u < s j.succ → s j.castSucc ≤ v → v < s j.succ →
            dist (x u) (x v) ≤ 4 * M := by
  intro n; induction n with
  | zero =>
    intro t₀ _ ht₀_lt _ _ hn _ _
    have h1 : (T₀ : ℝ) ≤ (t₀ : ℝ) := by simpa using hn
    have h2 : (t₀ : ℝ) < (T₀ : ℝ) := NNReal.coe_lt_coe.mpr ht₀_lt
    linarith
  | succ n ih =>
    intro t₀ r₀ ht₀_lt _ hrT hn hr_gap hosc
    have ht₀T : (t₀ : ℝ) + 4 * δ ≤ ((T₀ + 1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add, NNReal.coe_one]; have := NNReal.coe_lt_coe.mpr ht₀_lt; linarith
    rcases step_partition_split x hδ0 hM hw3 hrT ht₀T hr_gap hosc with
      ⟨t₁, r₁, htr₁, hr₁T, hgap0, hr₁, hosc0, hosc1⟩
    by_cases ht₁_ge : T₀ ≤ t₁
    · exact ⟨t₁, 0, ![t₀, t₁], ht₁_ge, htr₁.trans hr₁T, rfl, rfl,
        Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
          fin_cases j
          simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Matrix.cons_val_zero,
            Fin.succ_zero_eq_one, Matrix.cons_val_one]
          exact NNReal.coe_lt_coe.mp (by linarith),
        fun j ↦ by fin_cases j; simpa using hgap0,
        fun j u v hu1 hu2 hv1 hv2 ↦ by fin_cases j; exact hosc0 u v hu1 hu2 hv1 hv2⟩
    · have ht₁_lt : t₁ < T₀ := not_le.mp ht₁_ge
      have hgap₁ : 3 / 2 * δ ≤ (r₁ : ℝ) - (t₁ : ℝ) := hr₁.elim
        (fun ⟨hr₁_eq, _⟩ ↦ by
          have h1 : (r₁ : ℝ) = (T₀ : ℝ) + 1 := by
            simpa [NNReal.coe_add, NNReal.coe_one] using congrArg NNReal.toReal hr₁_eq
          have h2 : (t₁ : ℝ) < (T₀ : ℝ) := NNReal.coe_lt_coe.mpr ht₁_lt
          linarith)
        id
      rcases ih t₁ r₁ ht₁_lt htr₁ hr₁T (by push_cast at hn; linarith) hgap₁ hosc1 with
        ⟨T, k', s', hT₀, hT₁, hs'0, hs'T, hs'mono, hgap', hosc'⟩
      rcases cons_partition_of_step hδ0 hgap0 hosc0 hs'0 hs'T hs'mono hgap' hosc' with
        ⟨k, s, hs0, hsT, hs, hgap, hosc_all⟩
      exact ⟨T, k, s, hT₀, hT₁, hs0, hsT, hs, hgap, hosc_all⟩

/-- **Interior-horizon Billingsley modulus bound**: for $0 < \delta < 1/4$ and $M \ge 0$, if
$w''_{T_0 + 1}(x, 3\delta) \le M$ and the initial oscillation on $[0, 2\delta)$ is at most $M$,
then there exists a horizon $T \in [T_0, T_0 + 1]$ with $w'_T(x, \delta) \le 4 M$. -/
theorem exists_horizon_skorokhodStepModulusAt_le_of_skorokhodModulus3At (x : SkorokhodSpace E)
    (T₀ : ℝ≥0) {δ M : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hM : 0 ≤ M)
    (hw3 : skorokhodModulus3At x (T₀ + 1) (3 * δ) ≤ M)
    (h0 : ∀ s : ℝ≥0, (s : ℝ) < 2 * δ → dist (x s) (x 0) ≤ M) :
    ∃ T ∈ Set.Icc T₀ (T₀ + 1), skorokhodStepModulusAt x T δ ≤ 4 * M := by
  by_cases hT₀_small : (T₀ : ℝ) < 2 * δ
  · let T : ℝ≥0 := ⟨2 * δ, by positivity⟩
    have hT_pos : 0 < T := NNReal.coe_pos.mp (by change 0 < 2 * δ; positivity)
    have hT_ge : T₀ ≤ T := NNReal.coe_le_coe.mp (by change (T₀ : ℝ) ≤ 2 * δ; linarith)
    have hT_le : T ≤ T₀ + 1 := NNReal.coe_le_coe.mp (by
      rw [NNReal.coe_add, NNReal.coe_one]
      change 2 * δ ≤ (T₀ : ℝ) + 1; linarith [NNReal.coe_nonneg T₀])
    refine ⟨T, ⟨hT_ge, hT_le⟩, skorokhodStepModulusAt_le_of_partition (k := 0) (s := ![0, T])
      (by linarith) rfl rfl (Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j; exact hT_pos)
      (fun j ↦ by fin_cases j; change δ < 2 * δ - 0; linarith)
      (fun j u v _ hu2 _ hv2 ↦ ?_)⟩
    fin_cases j
    linarith [dist_triangle_right (x u) (x v) (x 0),
      h0 u (NNReal.coe_lt_coe.mpr hu2), h0 v (NNReal.coe_lt_coe.mpr hv2)]
  · obtain ⟨n, hn⟩ := exists_nat_gt ((T₀ : ℝ) / δ)
    let r₀ : ℝ≥0 := ⟨2 * δ, by positivity⟩
    have hr₀T : r₀ ≤ T₀ + 1 := NNReal.coe_le_coe.mp (by
      rw [NNReal.coe_add, NNReal.coe_one]; change 2 * δ ≤ (T₀ : ℝ) + 1; linarith)
    have h0_lt_T₀ : (0 : ℝ≥0) < T₀ := NNReal.coe_lt_coe.mp (by rw [NNReal.coe_zero]; linarith)
    rcases exists_interior_partition_from_at x hδ0 hδ4 hM hw3 n 0 r₀ h0_lt_T₀ bot_le hr₀T
      (by have := (div_lt_iff₀ hδ0).mp hn; change (T₀ : ℝ) - 0 ≤ (n : ℝ) * δ; linarith)
      (by change 3 / 2 * δ ≤ 2 * δ - 0; linarith)
      (fun u v _ hu2 _ hv2 ↦ by
        linarith [dist_triangle_right (x u) (x v) (x 0), h0 u hu2, h0 v hv2])
      with ⟨T, k, s, hT₀, hT₁, hs0, hsT, hs, hgap, hosc⟩
    exact ⟨T, ⟨hT₀, hT₁⟩, skorokhodStepModulusAt_le_of_partition (by linarith) hs0 hsT hs hgap hosc⟩

private lemma nat_lt_of_partition_gap_at {k : ℕ} {s : Fin (k + 2) → ℝ≥0} {T : ℝ≥0} {δ : ℝ}
    (hs0 : s 0 = 0) (hsT : s (Fin.last (k + 1)) = T)
    (hgap : ∀ j : Fin (k + 1), δ < (s j.succ : ℝ) - (s j.castSucc : ℝ)) :
    ((k + 1 : ℕ) : ℝ) * δ < (T : ℝ) := by
  let g : ℕ → ℝ := fun i ↦ if hi : i < k + 2 then (s ⟨i, hi⟩ : ℝ) else 0
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j (_ : j ∈ Finset.univ) ↦
    hgap j
  have htel : ∑ j : Fin (k + 1), ((s j.succ : ℝ) - (s j.castSucc : ℝ)) = (T : ℝ) := by
    have hcongr : ∑ j : Fin (k + 1), ((s j.succ : ℝ) - (s j.castSucc : ℝ)) =
        ∑ j : Fin (k + 1), (g (j.1 + 1) - g j.1) :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [g]
        rw [dite_eq_left (show j.1 + 1 < k + 2 from j.succ.isLt),
          dite_eq_left (show j.1 < k + 2 from j.castSucc.isLt)]; rfl
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun i ↦ g (i + 1) - g i), Finset.sum_range_sub g (k + 1)]
    simp only [g, Nat.lt_succ_self, Nat.zero_lt_succ, ↓reduceDIte]
    change (s (Fin.last (k + 1)) : ℝ) - (s 0 : ℝ) = (T : ℝ); simp [hs0, hsT]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, htel] at hsum_lt
  exact hsum_lt

end HorizonModuli

/-! ### 2. Arzelà–Ascoli Compactness Criterion on $D([0, \infty), E)$ -/

section ArzelaAscoli

private noncomputable def partIdxAt {k : ℕ} (s : Fin (k + 2) → ℝ≥0) (t : ℝ≥0) : Fin (k + 2) := by
  classical
  exact if h : (Finset.univ.filter fun i ↦ s i ≤ t).Nonempty then
    (Finset.univ.filter fun i ↦ s i ≤ t).max' h else 0

private lemma partIdxAt_eq_of_mem_Ico {k : ℕ} {s : Fin (k + 2) → ℝ≥0} (hs : StrictMono s)
    (j : Fin (k + 1)) {t : ℝ≥0} (ht1 : s j.castSucc ≤ t) (ht2 : t < s j.succ) :
    partIdxAt s t = j.castSucc := by
  dsimp only [partIdxAt]; split_ifs with h
  · refine le_antisymm (Finset.max'_le _ h j.castSucc fun i hi ↦ ?_)
      (Finset.le_max' _ j.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩))
    by_contra! hgt
    exact not_le.mpr ht2 ((hs.monotone (Fin.le_iff_val_le_val.mpr
      (Nat.succ_le_of_lt hgt))).trans (Finset.mem_filter.mp hi).2)
  · exact absurd ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩⟩ h

private lemma partIdxAt_eq_last_of_ge {k : ℕ} {s : Fin (k + 2) → ℝ≥0}
    {t : ℝ≥0} (ht : s (Fin.last (k + 1)) ≤ t) :
    partIdxAt s t = Fin.last (k + 1) := by
  dsimp only [partIdxAt]; split_ifs with h
  · exact le_antisymm (Fin.le_last _) (Finset.le_max' _ (Fin.last (k + 1))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
  · exact absurd ⟨Fin.last (k + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩ h

private lemma exists_mem_Ico_of_partAt {k : ℕ} {s : Fin (k + 2) → ℝ≥0}
    (hs0 : s 0 = 0) {T : ℝ≥0} (hsT : s (Fin.last (k + 1)) = T) {t : ℝ≥0} (htT : t < T) :
    ∃ j : Fin (k + 1), s j.castSucc ≤ t ∧ t < s j.succ := by
  classical
  let S := Finset.univ.filter fun i : Fin (k + 2) ↦ s i ≤ t
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hs0]⟩⟩
  let m := S.max' hne; have hm_le : s m ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  have hm_lt : m < Fin.last (k + 1) := by
    by_contra! hge; rw [le_antisymm (Fin.le_last m) hge, hsT] at hm_le; exact not_lt_of_ge hm_le htT
  let j : Fin (k + 1) := ⟨m.1, hm_lt⟩; have hcs : j.castSucc = m := Fin.ext rfl
  refine ⟨j, hcs.symm ▸ hm_le, ?_⟩; by_contra! hle
  exact not_lt_of_ge (Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
    (show m < j.succ from hcs ▸ j.castSucc_lt_succ)

private noncomputable def stepPathAt {E : Type*} [TopologicalSpace E] {k : ℕ}
    {s : Fin (k + 2) → ℝ≥0} {T : ℝ≥0} (hs0 : s 0 = 0) (hsT : s (Fin.last (k + 1)) = T)
    (hs : StrictMono s) (y : Fin (k + 2) → E) : SkorokhodSpace E :=
  ⟨fun t ↦ y (partIdxAt s t), by
    classical
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rcases lt_or_ge t T with htT | hTt
      · rcases exists_mem_Ico_of_partAt hs0 hsT htT with ⟨j, hj1, hj2⟩
        change Tendsto (fun u ↦ y (partIdxAt s u)) (𝓝[>] t) (𝓝 (y (partIdxAt s t)))
        rw [partIdxAt_eq_of_mem_Ico hs j hj1 hj2]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hj2)] with u hu1 hu2
        rw [partIdxAt_eq_of_mem_Ico hs j (hj1.trans hu1.le) hu2]
      · change Tendsto (fun u ↦ y (partIdxAt s u)) (𝓝[>] t) (𝓝 (y (partIdxAt s t)))
        rw [partIdxAt_eq_last_of_ge (hsT.trans_le hTt)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu1
        rw [partIdxAt_eq_last_of_ge (hsT.trans_le (hTt.trans hu1.le))]
    · rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with rfl | ht
      · refine ⟨y 0, ?_⟩
        rw [show Iio (⊥ : ℝ≥0) = ∅ by ext u; simp, nhdsWithin_empty]; exact tendsto_bot
      let S := Finset.univ.filter fun i : Fin (k + 2) ↦ s i < t
      have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hs0]⟩⟩
      let m := S.max' hne
      have hm_lt_t : s m < t := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
      by_cases hm_last : m = Fin.last (k + 1)
      · refine ⟨y (Fin.last (k + 1)), tendsto_const_nhds.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds
          (isOpen_Ioi.mem_nhds (hsT ▸ hm_last ▸ hm_lt_t))] with u hu
        rw [partIdxAt_eq_last_of_ge (hsT.trans_le hu.le)]
      · have hm_lt_last : m < Fin.last (k + 1) := lt_of_le_of_ne (Fin.le_last m) hm_last
        let j : Fin (k + 1) := ⟨m.1, hm_lt_last⟩; have hcs : j.castSucc = m := Fin.ext rfl
        have ht_le_succ : t ≤ s j.succ := by
          by_contra! hlt
          exact not_lt_of_ge (Finset.le_max' S j.succ
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
            (show m < j.succ from hcs ▸ j.castSucc_lt_succ)
        refine ⟨y j.castSucc, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (hcs.symm ▸ hm_lt_t))] with u h1 h2
        rw [partIdxAt_eq_of_mem_Ico hs j h2.le (h1.trans_le ht_le_succ)]⟩

private lemma fin_sum_succ_sub_castSucc {k : ℕ} (F : Fin (k + 2) → ℝ) :
    ∑ j : Fin (k + 1), (F j.succ - F j.castSucc) = F (Fin.last (k + 1)) - F 0 := by
  induction k with
  | zero => simp [Fin.last]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    rw [ih (fun i ↦ F i.castSucc)]; simp [Fin.last]

private noncomputable def pwLinHalfLineAt {k : ℕ} (t s : Fin (k + 2) → ℝ) (x : ℝ) : ℝ :=
  (∑ j : Fin (k + 1),
    (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) *
      (max (t j.castSucc) (min (t j.succ) x) - t j.castSucc)) +
    max 0 (x - t (Fin.last (k + 1)))

private lemma monotone_pwLinHalfLineAt {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (hs : StrictMono s) : Monotone (pwLinHalfLineAt t s) := fun _ _ hxy ↦
  add_le_add
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (sub_le_sub_right (max_le_max le_rfl (min_le_min le_rfl hxy)) _)
      (div_nonneg (sub_nonneg.mpr (hs.monotone (Fin.castSucc_le_succ j)))
        (sub_nonneg.mpr (ht.monotone (Fin.castSucc_le_succ j)))))
    (max_le_max le_rfl (sub_le_sub_right hxy _))

private lemma pwLinHalfLineAt_eq_on_Icc {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (hs0 : s 0 = 0) (m : Fin (k + 1)) {x : ℝ}
    (hx_ge : t m.castSucc ≤ x) (hx_le : x ≤ t m.succ) :
    pwLinHalfLineAt t s x =
      s m.castSucc +
        (s m.succ - s m.castSucc) / (t m.succ - t m.castSucc) * (x - t m.castSucc) := by
  let val : ℝ :=
    s m.castSucc + (s m.succ - s m.castSucc) / (t m.succ - t m.castSucc) * (x - t m.castSucc)
  let F : Fin (k + 2) → ℝ := fun i ↦ if i ≤ m.castSucc then s i else val
  have hterms : ∀ j : Fin (k + 1),
      (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) *
        (max (t j.castSucc) (min (t j.succ) x) - t j.castSucc) = F j.succ - F j.castSucc := by
    intro j; dsimp only [F]
    rcases lt_trichotomy j m with hlt | rfl | hgt
    · have hj_succ : j.succ ≤ m.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      simp only [hj_succ, (Fin.castSucc_le_succ j).trans hj_succ, ↓reduceIte,
        min_eq_left ((ht.monotone hj_succ).trans hx_ge),
        max_eq_right (ht.monotone (Fin.castSucc_le_succ j)),
        div_mul_cancel₀ _ (sub_ne_zero.mpr (ht j.castSucc_lt_succ).ne')]
    · simp only [not_le.mpr j.castSucc_lt_succ, le_rfl, ↓reduceIte, min_eq_right hx_le,
        max_eq_right hx_ge, val]; ring
    · have hx_cs : x ≤ t j.castSucc := hx_le.trans (ht.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
      simp only [not_le.mpr (Fin.castSucc_lt_castSucc_iff.mpr hgt),
        not_le.mpr ((Fin.castSucc_lt_castSucc_iff.mpr hgt).trans j.castSucc_lt_succ), ↓reduceIte,
        min_eq_right (hx_cs.trans (ht.monotone (Fin.castSucc_le_succ j))),
        max_eq_left hx_cs, sub_self, mul_zero]
  dsimp only [pwLinHalfLineAt]
  rw [max_eq_left (sub_nonpos.mpr (hx_le.trans (ht.monotone (Fin.le_last m.succ)))), add_zero,
    Finset.sum_congr rfl fun j _ ↦ hterms j, fin_sum_succ_sub_castSucc F]
  simp [F, hs0, not_le.mpr (Fin.castSucc_lt_last m), val]

private lemma pwLinHalfLineAt_eq_of_ge {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (hs0 : s 0 = 0) {x : ℝ} (hx : t (Fin.last (k + 1)) ≤ x) :
    pwLinHalfLineAt t s x = s (Fin.last (k + 1)) + (x - t (Fin.last (k + 1))) := by
  dsimp only [pwLinHalfLineAt]
  rw [Finset.sum_congr rfl (fun j _ ↦ by
      rw [min_eq_left ((ht.monotone (Fin.le_last j.succ)).trans hx),
        max_eq_right (ht.monotone (Fin.castSucc_le_succ j)),
        div_mul_cancel₀ _ (sub_ne_zero.mpr (ht j.castSucc_lt_succ).ne')]),
    fin_sum_succ_sub_castSucc s, hs0, sub_zero, max_eq_right (sub_nonneg.mpr hx)]

private lemma pwLinHalfLineAt_apply_node {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (hs0 : s 0 = 0) (i : Fin (k + 2)) : pwLinHalfLineAt t s (t i) = s i :=
  Fin.lastCases (by rw [pwLinHalfLineAt_eq_of_ge ht hs0 le_rfl, sub_self, add_zero])
    (fun j ↦ by
      rw [pwLinHalfLineAt_eq_on_Icc ht hs0 j le_rfl (ht.monotone (Fin.castSucc_le_succ j)),
        sub_self, mul_zero, add_zero]) i

private lemma exists_mem_Ico_real_part {k : ℕ} {t : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) {x : ℝ} (hx0 : 0 ≤ x) (hx_lt : x < t (Fin.last (k + 1))) :
    ∃ j : Fin (k + 1), t j.castSucc ≤ x ∧ x < t j.succ := by
  classical
  let S : Finset (Fin (k + 2)) := Finset.univ.filter fun i ↦ t i ≤ x
  have h0S : (0 : Fin (k + 2)) ∈ S := by simp [S, ht0, hx0]
  let m : Fin (k + 2) := S.max' ⟨0, h0S⟩
  have hm_le : t m ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hm_lt : m < Fin.last (k + 1) := by
    by_contra! hge; rw [le_antisymm (Fin.le_last m) hge] at hm_le; linarith
  let j : Fin (k + 1) := ⟨m.1, hm_lt⟩; have hj_cast : j.castSucc = m := Fin.ext rfl
  refine ⟨j, hj_cast.symm ▸ hm_le, ?_⟩; by_contra! hle
  exact not_lt_of_ge (Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
    (show m < j.succ from hj_cast ▸ j.castSucc_lt_succ)

private lemma pwLinHalfLineAt_maps_Ico {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (hs : StrictMono s) (hs0 : s 0 = 0) (m : Fin (k + 1)) {x : ℝ}
    (hx_ge : t m.castSucc ≤ x) (hx_lt : x < t m.succ) :
    s m.castSucc ≤ pwLinHalfLineAt t s x ∧ pwLinHalfLineAt t s x < s m.succ := by
  refine ⟨(pwLinHalfLineAt_apply_node ht hs0 m.castSucc).symm.trans_le
    (monotone_pwLinHalfLineAt ht hs hx_ge), ?_⟩
  rw [pwLinHalfLineAt_eq_on_Icc ht hs0 m hx_ge hx_lt.le]
  have hden : 0 < t m.succ - t m.castSucc := sub_pos.mpr (ht m.castSucc_lt_succ)
  have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right hx_lt (t m.castSucc))
    (div_pos (sub_pos.mpr (hs m.castSucc_lt_succ)) hden)
  rw [div_mul_cancel₀ _ hden.ne'] at hmul; linarith

private lemma pwLinHalfLineAt_left_inv {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (hs0 : s 0 = 0) (hs : StrictMono s)
    {x : ℝ} (hx0 : 0 ≤ x) : pwLinHalfLineAt s t (pwLinHalfLineAt t s x) = x := by
  rcases lt_or_ge x (t (Fin.last (k + 1))) with hx_lt | hx_ge
  · rcases exists_mem_Ico_real_part ht0 hx0 hx_lt with ⟨m, hm_ge, hm_lt⟩
    have hm_maps := pwLinHalfLineAt_maps_Ico ht hs hs0 m hm_ge hm_lt
    rw [pwLinHalfLineAt_eq_on_Icc hs ht0 m hm_maps.1 hm_maps.2.le,
      pwLinHalfLineAt_eq_on_Icc ht hs0 m hm_ge hm_lt.le]
    have ht_ne := sub_ne_zero.mpr (ht m.castSucc_lt_succ).ne'
    have hs_ne := sub_ne_zero.mpr (hs m.castSucc_lt_succ).ne'
    field_simp [ht_ne, hs_ne]; ring
  · rw [pwLinHalfLineAt_eq_of_ge ht hs0 hx_ge, pwLinHalfLineAt_eq_of_ge hs ht0 (by linarith)]; ring

private lemma pwLinHalfLineAt_sub_self_abs_le {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (hs0 : s 0 = 0)
    {ε : ℝ} (h_close : ∀ i : Fin (k + 2), |s i - t i| ≤ ε)
    {x : ℝ} (hx0 : 0 ≤ x) : |pwLinHalfLineAt t s x - x| ≤ ε := by
  rcases lt_or_ge x (t (Fin.last (k + 1))) with hx_lt | hx_ge
  · rcases exists_mem_Ico_real_part ht0 hx0 hx_lt with ⟨m, hm_ge, hm_lt⟩
    rw [pwLinHalfLineAt_eq_on_Icc ht hs0 m hm_ge hm_lt.le]
    let α : ℝ := (x - t m.castSucc) / (t m.succ - t m.castSucc)
    have hden : 0 < t m.succ - t m.castSucc := sub_pos.mpr (ht m.castSucc_lt_succ)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hm_ge) hden.le
    have hα1 : α ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hm_lt.le _)
    have hid : s m.castSucc +
        (s m.succ - s m.castSucc) / (t m.succ - t m.castSucc) * (x - t m.castSucc) - x =
        (1 - α) * (s m.castSucc - t m.castSucc) + α * (s m.succ - t m.succ) := by
      dsimp only [α]; have hne := hden.ne'; field_simp [hne]; ring
    rw [hid]
    calc |(1 - α) * (s m.castSucc - t m.castSucc) + α * (s m.succ - t m.succ)|
      _ ≤ (1 - α) * |s m.castSucc - t m.castSucc| + α * |s m.succ - t m.succ| :=
        (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0])
      _ ≤ (1 - α) * ε + α * ε := add_le_add
        (mul_le_mul_of_nonneg_left (h_close m.castSucc) (sub_nonneg.mpr hα1))
        (mul_le_mul_of_nonneg_left (h_close m.succ) hα0)
      _ = ε := by ring
  · rw [pwLinHalfLineAt_eq_of_ge ht hs0 hx_ge]
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h_close (Fin.last (k + 1))

private noncomputable def pwLinearTimeChangeAt {k : ℕ} {t s : Fin (k + 2) → ℝ≥0}
    (ht0 : t 0 = 0) (ht : StrictMono t) (hs0 : s 0 = 0) (hs : StrictMono s) : TimeChange :=
  let t' : Fin (k + 2) → ℝ := fun i ↦ (t i : ℝ)
  let s' : Fin (k + 2) → ℝ := fun i ↦ (s i : ℝ)
  have ht0' : t' 0 = 0 := by simp [t', ht0]
  have hs0' : s' 0 = 0 := by simp [s', hs0]
  have ht' : StrictMono t' := fun _ _ h ↦ NNReal.coe_lt_coe.mpr (ht h)
  have hs' : StrictMono s' := fun _ _ h ↦ NNReal.coe_lt_coe.mpr (hs h)
  let f : ℝ≥0 → ℝ≥0 := fun x ↦ ⟨pwLinHalfLineAt t' s' x.1,
    (by rw [pwLinHalfLineAt_apply_node ht' hs0' 0, hs0'] :
      0 ≤ pwLinHalfLineAt t' s' (t' 0)).trans
      (monotone_pwLinHalfLineAt ht' hs' (by rw [ht0']; exact NNReal.coe_nonneg x))⟩
  let g : ℝ≥0 → ℝ≥0 := fun y ↦ ⟨pwLinHalfLineAt s' t' y.1,
    (by rw [pwLinHalfLineAt_apply_node hs' ht0' 0, ht0'] :
      0 ≤ pwLinHalfLineAt s' t' (s' 0)).trans
      (monotone_pwLinHalfLineAt hs' ht' (by rw [hs0']; exact NNReal.coe_nonneg y))⟩
  { toFun := f, invFun := g,
    left_inv := fun x ↦
      Subtype.ext (pwLinHalfLineAt_left_inv ht0' ht' hs0' hs' (NNReal.coe_nonneg x)),
    right_inv := fun y ↦
      Subtype.ext (pwLinHalfLineAt_left_inv hs0' hs' ht0' ht' (NNReal.coe_nonneg y)),
    map_rel_iff' := fun {x y} ↦
      ⟨fun h ↦ Subtype.coe_le_coe.mp (by
          have hle : pwLinHalfLineAt s' t' (pwLinHalfLineAt t' s' (x : ℝ)) ≤
              pwLinHalfLineAt s' t' (pwLinHalfLineAt t' s' (y : ℝ)) :=
            monotone_pwLinHalfLineAt hs' ht' (Subtype.coe_le_coe.mpr h)
          rwa [pwLinHalfLineAt_left_inv ht0' ht' hs0' hs' (NNReal.coe_nonneg x),
            pwLinHalfLineAt_left_inv ht0' ht' hs0' hs' (NNReal.coe_nonneg y)] at hle),
        fun h ↦ monotone_pwLinHalfLineAt ht' hs' h⟩ }

private lemma isCadlag_of_uniformOn_Iic_pow_half {E : Type*} [MetricSpace E]
    {g : ℕ → SkorokhodSpace E} {f : ℝ≥0 → E}
    (h : ∀ T : ℝ≥0, ∃ (K_set : Set E) (m₀ : ℕ), IsCompact K_set ∧
      (∀ m ≥ m₀, ∀ t ≤ T, g m t ∈ K_set) ∧
      ∀ m ≥ m₀, ∀ t ≤ T, dist (f t) (g m t) ≤ (1 / 2 : ℝ) ^ m) : IsCadlag f := by
  have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨fun t ↦ Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨_, m₀, _, _, hbound⟩ := h (t + 1)
    obtain ⟨m, hm₀, hm⟩ := ((eventually_ge_atTop m₀).and
      (hpow.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3)))).exists
    rcases Metric.tendsto_nhdsWithin_nhds.mp ((g m).isRightContinuous t)
      (ε / 3) (by linarith) with ⟨δ, hδ, hgm⟩
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hts hdist ↦ ?_⟩
    have hs_le : s ≤ t + 1 := NNReal.coe_le_coe.mp (by
      rw [NNReal.coe_add, NNReal.coe_one]
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hts))] at hdist
      linarith [min_le_right δ 1])
    linarith [dist_triangle4 (f s) (g m s) (g m t) (f t), dist_comm (f t) (g m t),
      hbound m hm₀ s hs_le, hbound m hm₀ t le_self_add, hgm hts (hdist.trans_le (min_le_left δ 1))]
  · rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · refine ⟨f 0, ?_⟩
      rw [show Iio (⊥ : ℝ≥0) = ∅ by ext u; simp, nhdsWithin_empty]; exact tendsto_bot
    obtain ⟨K_set, m₀, hK_comp, hK_mem, hbound⟩ := h t
    choose L hL using fun m ↦ (g m).isCadlag.tendsto_nhdsLT t
    have hL_mem : ∀ m ≥ m₀, L m ∈ K_set := fun m hm ↦ by
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
      exact hK_comp.isClosed.mem_of_tendsto (hL m)
        (Eventually.mono self_mem_nhdsWithin fun s hs ↦ hK_mem m hm s hs.le)
    have hL_cauchy : CauchySeq (fun k : ℕ ↦ L (m₀ + k)) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := (hpow.eventually (Iio_mem_nhds
        (by linarith : 0 < ε / 2))).exists_forall_of_atTop
      refine ⟨N, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
      have hle' : dist (L (m₀ + k₁)) (L (m₀ + k₂)) ≤
          (1 / 2 : ℝ) ^ (m₀ + k₁) + (1 / 2 : ℝ) ^ (m₀ + k₂) := by
        refine le_of_tendsto ((hL (m₀ + k₁)).dist (hL (m₀ + k₂))) ?_
        filter_upwards [self_mem_nhdsWithin] with s hst
        linarith [dist_triangle (g (m₀ + k₁) s) (f s) (g (m₀ + k₂) s),
          dist_comm (g (m₀ + k₁) s) (f s),
          hbound (m₀ + k₁) (by omega) s hst.le, hbound (m₀ + k₂) (by omega) s hst.le]
      have hp1 : (1 / 2 : ℝ) ^ (m₀ + k₁) ≤ (1 / 2 : ℝ) ^ k₁ :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      have hp2 : (1 / 2 : ℝ) ^ (m₀ + k₂) ≤ (1 / 2 : ℝ) ^ k₂ :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith [hN k₁ hk₁, hN k₂ hk₂]
    obtain ⟨Lstar, _, φ, hφ_mono, hLstar_sub⟩ :=
      hK_comp.tendsto_subseq fun k ↦ hL_mem (m₀ + k) (by omega)
    have hLstar := tendsto_nhds_of_cauchySeq_of_subseq hL_cauchy hφ_mono.tendsto_atTop hLstar_sub
    refine ⟨Lstar, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨k, hk1, hk2⟩ := (((hpow.comp (tendsto_add_atTop_nat m₀)).eventually
      (Iio_mem_nhds (by linarith : 0 < ε / 3))).and
      (hLstar.eventually (Metric.ball_mem_nhds Lstar (by linarith : 0 < ε / 3)))).exists
    rcases Metric.tendsto_nhdsWithin_nhds.mp (hL (m₀ + k)) (ε / 3) (by linarith) with
      ⟨δ, hδ, hgm⟩
    refine ⟨δ, hδ, fun s hst hdist ↦ ?_⟩
    have hpow_k : (1 / 2 : ℝ) ^ (m₀ + k) < ε / 3 := by simpa [add_comm] using hk1
    exact (dist_triangle4 (f s) (g (m₀ + k) s) (L (m₀ + k)) Lstar).trans_lt
      (by linarith [hbound (m₀ + k) (by omega) s hst.le, hgm hst hdist, Metric.mem_ball.mp hk2])

private lemma exists_subseq_diag {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ → ∃ θ : ℕ → ℕ, StrictMono θ ∧ P m (ψ ∘ θ))
    (hsub : ∀ (m : ℕ) (ψ ρ : ℕ → ℕ), StrictMono ρ → P m ψ → P m (ψ ∘ ρ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, P m (fun n ↦ φ (m + 1 + n)) := by
  classical
  let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := Nat.rec ⟨id, strictMono_id⟩ fun m ⟨ψ, hψ⟩ ↦
    ⟨ψ ∘ (hstep m ψ hψ).choose, hψ.comp (hstep m ψ hψ).choose_spec.1⟩
  have hcomp : ∀ m k : ℕ, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (seq (m + k)).1 = (seq m).1 ∘ ρ := by
    intro m k; induction k with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ k ih =>
      rcases ih with ⟨ρ, hρ, heq⟩
      let θ := (hstep (m + k) (seq (m + k)).1 (seq (m + k)).2).choose
      exact ⟨ρ ∘ θ, hρ.comp (hstep (m + k) (seq (m + k)).1 (seq (m + k)).2).choose_spec.1,
        by change (seq (m + k)).1 ∘ θ = (seq m).1 ∘ (ρ ∘ θ); rw [heq]; rfl⟩
  let φ : ℕ → ℕ := fun n ↦ (seq n).1 n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    (seq n).2 (lt_of_le_of_lt ((hstep n (seq n).1 (seq n).2).choose_spec.1.id_le n)
      ((hstep n (seq n).1 (seq n).2).choose_spec.1 (Nat.lt_succ_self n)))
  refine ⟨φ, hφ_mono, fun m ↦ ?_⟩
  let tailIdx : ℕ → ℕ := fun n ↦ (hcomp (m + 1) n).choose (m + 1 + n)
  have htail_eq : (fun n ↦ φ (m + 1 + n)) = (seq (m + 1)).1 ∘ tailIdx :=
    funext fun n ↦ congrFun (hcomp (m + 1) n).choose_spec.2 (m + 1 + n)
  rw [htail_eq]
  refine hsub m (seq (m + 1)).1 tailIdx (fun a b hab ↦ ?_)
    (hstep m (seq m).1 (seq m).2).choose_spec.2
  have hlt : φ (m + 1 + a) < φ (m + 1 + b) := hφ_mono (by omega)
  rw [congrFun htail_eq a, congrFun htail_eq b] at hlt
  exact (seq (m + 1)).2.lt_iff_lt.mp hlt

private def LevelStepProp {E : Type*} [PseudoMetricSpace E]
    (K : ℕ → Set E) (δm : ℕ → ℝ) (fn : ℕ → SkorokhodSpace E) (m : ℕ) (ψ : ℕ → ℕ) : Prop :=
  ∃ (r : ℕ) (Tstar : ℝ≥0) (s : Fin (r + 2) → ℝ≥0) (y : Fin (r + 2) → E)
    (t : ℕ → Fin (r + 2) → ℝ≥0),
    ((m + 1 : ℕ) : ℝ≥0) ≤ Tstar ∧ Tstar ≤ ((m + 2 : ℕ) : ℝ≥0) ∧
    s 0 = 0 ∧ s (Fin.last (r + 1)) = Tstar ∧ StrictMono s ∧
    (∀ j : Fin (r + 1), δm m ≤ (s j.succ : ℝ) - (s j.castSucc : ℝ)) ∧
    (∀ i, y i ∈ K (m + 2)) ∧
    (∀ n, t n 0 = 0 ∧ t n (Fin.last (r + 1)) ≤ ((m + 2 : ℕ) : ℝ≥0) ∧ StrictMono (t n) ∧
      (∀ j : Fin (r + 1), δm m < (t n j.succ : ℝ) - (t n j.castSucc : ℝ)) ∧
      ∀ (j : Fin (r + 1)) (u v : ℝ≥0), t n j.castSucc ≤ u → u < t n j.succ →
        t n j.castSucc ≤ v → v < t n j.succ →
          dist (fn (ψ n) u) (fn (ψ n) v) < (1 / 2 : ℝ) ^ (m + 1)) ∧
    (∀ i, Tendsto (fun n ↦ (t n i : ℝ)) atTop (𝓝 (s i : ℝ))) ∧
    (∀ i, Tendsto (fun n ↦ fn (ψ n) (t n i)) atTop (𝓝 (y i)))

private lemma levelStepProp_extract {E : Type*} [MetricSpace E]
    (K : ℕ → Set E) (hK : ∀ N : ℕ, IsCompact (K N)) (δ : ℕ → ℕ → ℝ) {fn : ℕ → SkorokhodSpace E}
    (hfn : ∀ n N : ℕ, (∀ t ≤ (N : ℝ≥0), fn n t ∈ K N) ∧
      ∀ k : ℕ, ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
        skorokhodStepModulusAt (fn n) T (δ N k) ≤ 1 / ((k : ℝ) + 1))
    {km : ℕ → ℕ} (hkm : ∀ m : ℕ, 1 / ((km m : ℝ) + 1) < (1 / 2 : ℝ) ^ (m + 1))
    {δm : ℕ → ℝ} (hδm_pos : ∀ m, 0 < δm m) (hδm_le1 : ∀ m, δm m ≤ δ (m + 1) (km m))
    (hδm_le4 : ∀ m, δm m ≤ 1 / 4) (m : ℕ) (ψ : ℕ → ℕ) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ LevelStepProp K δm fn m (ψ ∘ θ) := by
  classical
  have hpart_ex : ∀ n : ℕ, ∃ (r : ℕ) (t : Fin (r + 2) → ℝ≥0),
      t 0 = 0 ∧ ((m + 1 : ℕ) : ℝ≥0) ≤ t (Fin.last (r + 1)) ∧
      t (Fin.last (r + 1)) ≤ ((m + 2 : ℕ) : ℝ≥0) ∧ StrictMono t ∧
      (∀ j : Fin (r + 1), δm m < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
      ∀ (j : Fin (r + 1)) (u v : ℝ≥0), t j.castSucc ≤ u → u < t j.succ →
        t j.castSucc ≤ v → v < t j.succ →
          dist (fn (ψ n) u) (fn (ψ n) v) < (1 / 2 : ℝ) ^ (m + 1) := fun n ↦ by
    rcases (hfn (ψ n) (m + 1)).2 (km m) with ⟨Tn, ⟨hTn1, hTn2⟩, hTn_mod⟩
    have hδ_lt_Tn : δm m < (Tn : ℝ) := by
      have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (Tn : ℝ) :=
        (NNReal.coe_natCast (m + 1)).symm.trans_le (NNReal.coe_le_coe.mpr hTn1)
      have h1_le : (1 : ℝ) ≤ (Tn : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr (by omega : 1 ≤ m + 1); push_cast at hm1 this; linarith
      linarith [hδm_le4 m]
    rcases exists_partition_of_skorokhodStepModulusAt_lt (lt_of_lt_of_le (by positivity) hTn1)
      hδ_lt_Tn
      (((skorokhodStepModulusAt_mono_delta _ _ (hδm_le1 m)).trans hTn_mod).trans_lt (hkm m))
      with ⟨r, t, ht0, htT, ht_mono, ht_gap, ht_osc⟩
    have hTn_le_m2 : Tn ≤ ((m + 2 : ℕ) : ℝ≥0) := by convert hTn2 using 1; push_cast; ring
    exact ⟨r, t, ht0, htT ▸ hTn1, htT ▸ hTn_le_m2, ht_mono, ht_gap, ht_osc⟩
  choose rn tn htn0 htn_ge htn_le htn_mono htn_gap htn_osc using hpart_ex
  obtain ⟨M, hM⟩ := exists_nat_gt (((m + 2 : ℕ) : ℝ) / δm m)
  have hrn_lt : ∀ n, rn n < M := fun n ↦ by
    have h1 := (lt_div_iff₀ (hδm_pos m)).mpr
      ((nat_lt_of_partition_gap_at (htn0 n) rfl (htn_gap n)).trans_le
        (NNReal.coe_le_coe.mpr (htn_le n)))
    push_cast at h1 hM; exact Nat.cast_lt.mp (by linarith : ((rn n : ℕ) : ℝ) < ((M : ℕ) : ℝ))
  obtain ⟨r₀, hr₀_inf⟩ := Finite.exists_infinite_fiber (fun n ↦ (⟨rn n, hrn_lt n⟩ : Fin M))
  obtain ⟨θ₁, hθ₁_mono, hθ₁_eq⟩ := Filter.extraction_of_frequently_atTop
    (Filter.frequently_atTop.mpr fun a ↦ by
      obtain ⟨b, hb_mem, hb_gt⟩ := (Set.infinite_coe_iff.mp hr₀_inf).exists_gt a
      exact ⟨b, hb_gt.le, congrArg Fin.val (Set.mem_singleton_iff.mp hb_mem)⟩)
  let r : ℕ := r₀.1; have hθ₁_eq' : ∀ n, r = rn (θ₁ n) := fun n ↦ (hθ₁_eq n).symm
  let t₁ : ℕ → Fin (r + 2) → ℝ≥0 := fun n i ↦ tn (θ₁ n) (Fin.cast (by rw [hθ₁_eq' n]) i)
  obtain ⟨⟨s_real, y⟩, hy_mem_pi, θ₂, hθ₂_mono, hθ₂_tend⟩ :=
    ((isCompact_univ_pi fun _ : Fin (r + 2) ↦
        isCompact_Icc (a := (0 : ℝ)) (b := ((m + 2 : ℕ) : ℝ))).prod
      (isCompact_univ_pi fun _ : Fin (r + 2) ↦ hK (m + 2))).tendsto_subseq
      (x := fun n ↦ (fun i ↦ (t₁ n i : ℝ), fun i ↦ fn (ψ (θ₁ n)) (t₁ n i)))
      (fun n ↦ ⟨fun i _ ↦ ⟨NNReal.coe_nonneg _,
        NNReal.coe_le_coe.mpr (((htn_mono (θ₁ n)).monotone (Fin.le_last _)).trans (htn_le (θ₁ n)))⟩,
        fun i _ ↦ (hfn (ψ (θ₁ n)) (m + 2)).1 (t₁ n i)
          (((htn_mono (θ₁ n)).monotone (Fin.le_last _)).trans (htn_le (θ₁ n)))⟩)
  have hs_tend := tendsto_pi_nhds.mp ((continuous_fst.tendsto _).comp hθ₂_tend)
  have hy_tend := tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hθ₂_tend)
  let s : Fin (r + 2) → ℝ≥0 := fun i ↦ ⟨s_real i,
    ge_of_tendsto (hs_tend i) (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)⟩
  have hsgap : ∀ j : Fin (r + 1), δm m ≤ (s j.succ : ℝ) - (s j.castSucc : ℝ) := fun j ↦
    ge_of_tendsto ((hs_tend j.succ).sub (hs_tend j.castSucc))
      (Eventually.of_forall fun n ↦ (htn_gap (θ₁ (θ₂ n)) (Fin.cast (by rw [hθ₁_eq' (θ₂ n)]) j)).le)
  exact ⟨θ₁ ∘ θ₂, hθ₁_mono.comp hθ₂_mono, r, s (Fin.last (r + 1)), s, y, fun n ↦ t₁ (θ₂ n),
    NNReal.coe_le_coe.mp (ge_of_tendsto (hs_tend (Fin.last (r + 1)))
      (Eventually.of_forall fun n ↦ by
        simpa [t₁, Fin.cast_last] using NNReal.coe_le_coe.mpr (htn_ge (θ₁ (θ₂ n))))),
    NNReal.coe_le_coe.mp (le_of_tendsto (hs_tend (Fin.last (r + 1)))
      (Eventually.of_forall fun n ↦ by
        simpa [t₁, Fin.cast_last] using NNReal.coe_le_coe.mpr (htn_le (θ₁ (θ₂ n))))),
    Subtype.ext (tendsto_nhds_unique (hs_tend 0) (by simp [t₁, htn0])), rfl,
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ NNReal.coe_lt_coe.mp (by linarith [hsgap j, hδm_pos m]),
    hsgap, fun i ↦ hy_mem_pi.2 i (mem_univ i),
    fun n ↦ ⟨htn0 (θ₁ (θ₂ n)), by simpa [t₁, Fin.cast_last] using htn_le (θ₁ (θ₂ n)),
      fun a b hab ↦ htn_mono (θ₁ (θ₂ n)) (Fin.lt_def.mpr hab),
      fun j ↦ htn_gap (θ₁ (θ₂ n)) (Fin.cast (by rw [hθ₁_eq' (θ₂ n)]) j),
      fun j u v hu1 hu2 hv1 hv2 ↦
        htn_osc (θ₁ (θ₂ n)) (Fin.cast (by rw [hθ₁_eq' (θ₂ n)]) j) u v hu1 hu2 hv1 hv2⟩,
    hs_tend, hy_tend⟩

private lemma stepLimit_cauchy_on_Iic {E : Type*} [PseudoMetricSpace E]
    {fn : ℕ → SkorokhodSpace E} {φ : ℕ → ℕ} {rm : ℕ → ℕ} {Tstarm : ℕ → ℝ≥0}
    {sm : ∀ m, Fin (rm m + 2) → ℝ≥0} {ym : ∀ m, Fin (rm m + 2) → E}
    {tm : ∀ m, ℕ → Fin (rm m + 2) → ℝ≥0}
    (hTm1 : ∀ m, ((m + 1 : ℕ) : ℝ≥0) ≤ Tstarm m)
    (hsm0 : ∀ m, sm m 0 = 0) (hsmT : ∀ m, sm m (Fin.last (rm m + 1)) = Tstarm m)
    (hsm_mono : ∀ m, StrictMono (sm m))
    (htm_prop : ∀ m n, tm m n 0 = 0 ∧ tm m n (Fin.last (rm m + 1)) ≤ ((m + 2 : ℕ) : ℝ≥0) ∧
      StrictMono (tm m n) ∧
      (∀ j : Fin (rm m + 1), 0 < (tm m n j.succ : ℝ) - (tm m n j.castSucc : ℝ)) ∧
      ∀ (j : Fin (rm m + 1)) (u v : ℝ≥0), tm m n j.castSucc ≤ u → u < tm m n j.succ →
        tm m n j.castSucc ≤ v → v < tm m n j.succ →
          dist (fn (φ (m + 1 + n)) u) (fn (φ (m + 1 + n)) v) < (1 / 2 : ℝ) ^ (m + 1))
    (htm_tend : ∀ m i, Tendsto (fun n ↦ (tm m n i : ℝ)) atTop (𝓝 (sm m i : ℝ)))
    (hym_tend : ∀ m i, Tendsto (fun n ↦ fn (φ (m + 1 + n)) (tm m n i)) atTop (𝓝 (ym m i)))
    {T : ℝ≥0} {m₁ m₂ : ℕ} (hm₁ : T < ((m₁ + 1 : ℕ) : ℝ≥0))
    (hm₂ : T < ((m₂ + 1 : ℕ) : ℝ≥0)) {t : ℝ≥0} (ht : t ≤ T) :
    dist (stepPathAt (hsm0 m₁) (hsmT m₁) (hsm_mono m₁) (ym m₁) t)
      (stepPathAt (hsm0 m₂) (hsmT m₂) (hsm_mono m₂) (ym m₂) t) ≤
      (1 / 2 : ℝ) ^ m₁ + (1 / 2 : ℝ) ^ m₂ := by
  rcases exists_mem_Ico_of_partAt (hsm0 m₁) (hsmT m₁) (ht.trans_lt (hm₁.trans_le (hTm1 m₁))) with
    ⟨j₁, hj₁1, hj₁2⟩
  rcases exists_mem_Ico_of_partAt (hsm0 m₂) (hsmT m₂) (ht.trans_lt (hm₂.trans_le (hTm1 m₂))) with
    ⟨j₂, hj₂1, hj₂2⟩
  let b : ℝ≥0 := min (sm m₁ j₁.succ) (sm m₂ j₂.succ); have htb : t < b := lt_min hj₁2 hj₂2
  let u : ℝ≥0 := ⟨((t : ℝ) + (b : ℝ)) / 2, by positivity⟩
  have hEv (r s : ℕ) (j : Fin (rm r + 1)) (h1 : sm r j.castSucc < u) (h2 : u < sm r j.succ) :
      ∀ᶠ n in atTop, dist (fn (φ (r + 1 + (n + s))) u) (ym r j.castSucc) < (1 / 2 : ℝ) ^ r := by
    filter_upwards [((htm_tend r j.castSucc).comp (tendsto_add_atTop_nat s)).eventually
      (Iio_mem_nhds (NNReal.coe_lt_coe.mpr h1)),
      ((htm_tend r j.succ).comp (tendsto_add_atTop_nat s)).eventually
      (Ioi_mem_nhds (NNReal.coe_lt_coe.mpr h2)),
      ((hym_tend r j.castSucc).comp (tendsto_add_atTop_nat s)).eventually
      (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (r + 1)))]
      with n hlt1 hlt2 hball
    have hosc := (htm_prop r (n + s)).2.2.2.2 j u (tm r (n + s) j.castSucc)
      (NNReal.coe_le_coe.mp (le_of_lt hlt1)) (NNReal.coe_lt_coe.mp hlt2)
      le_rfl ((htm_prop r (n + s)).2.2.1 j.castSucc_lt_succ)
    simp only [Function.comp_apply] at hball
    linarith [dist_triangle (fn (φ (r + 1 + (n + s))) u)
      (fn (φ (r + 1 + (n + s))) (tm r (n + s) j.castSucc)) (ym r j.castSucc),
      show (1 / 2 : ℝ) ^ (r + 1) + (1 / 2 : ℝ) ^ (r + 1) = (1 / 2 : ℝ) ^ r by ring]
  obtain ⟨n, h1, h2⟩ := ((hEv m₁ m₂ j₁
    (NNReal.coe_lt_coe.mp (by change (sm m₁ j₁.castSucc : ℝ) < ((t : ℝ) + (b : ℝ)) / 2
                              linarith [NNReal.coe_le_coe.mpr hj₁1, NNReal.coe_lt_coe.mpr htb]))
    (NNReal.coe_lt_coe.mp (by
      change ((t : ℝ) + (b : ℝ)) / 2 < (sm m₁ j₁.succ : ℝ)
      linarith [NNReal.coe_lt_coe.mpr htb,
        NNReal.coe_le_coe.mpr (min_le_left (sm m₁ j₁.succ) (sm m₂ j₂.succ))]))).and
    (hEv m₂ m₁ j₂
    (NNReal.coe_lt_coe.mp (by change (sm m₂ j₂.castSucc : ℝ) < ((t : ℝ) + (b : ℝ)) / 2
                              linarith [NNReal.coe_le_coe.mpr hj₂1, NNReal.coe_lt_coe.mpr htb]))
    (NNReal.coe_lt_coe.mp (by
      change ((t : ℝ) + (b : ℝ)) / 2 < (sm m₂ j₂.succ : ℝ)
      linarith [NNReal.coe_lt_coe.mpr htb,
        NNReal.coe_le_coe.mpr (min_le_right (sm m₁ j₁.succ) (sm m₂ j₂.succ))])))).exists
  rw [show m₁ + 1 + (n + m₂) = m₂ + 1 + (n + m₁) by omega] at h1
  change dist (ym m₁ (partIdxAt (sm m₁) t)) (ym m₂ (partIdxAt (sm m₂) t)) ≤ _
  rw [partIdxAt_eq_of_mem_Ico (hsm_mono m₁) j₁ hj₁1 hj₁2,
    partIdxAt_eq_of_mem_Ico (hsm_mono m₂) j₂ hj₂1 hj₂2]
  linarith [dist_triangle_left (ym m₁ j₁.castSucc) (ym m₂ j₂.castSucc)
    (fn (φ (m₂ + 1 + (n + m₁))) u)]

private lemma stepPathAt_skorokhodCostAt_lt {E : Type*} [PseudoMetricSpace E]
    {x f : SkorokhodSpace E} {T : ℝ≥0} {m r : ℕ} {Tstar : ℝ≥0}
    {s t : Fin (r + 2) → ℝ≥0} {y : Fin (r + 2) → E}
    (hTstar : ((m + 1 : ℕ) : ℝ≥0) ≤ Tstar) (hT_lt : (T : ℝ) < (m : ℝ))
    (hs0 : s 0 = 0) (hsT : s (Fin.last (r + 1)) = Tstar) (hs_mono : StrictMono s)
    (ht0 : t 0 = 0) (ht_mono : StrictMono t) (lam : TimeChange)
    (hlam_coe : ∀ u : ℝ≥0,
      (lam u : ℝ) = pwLinHalfLineAt (fun i ↦ (t i : ℝ)) (fun i ↦ (s i : ℝ)) (u : ℝ))
    (ht_osc : ∀ (j : Fin (r + 1)) (u v : ℝ≥0), t j.castSucc ≤ u → u < t j.succ →
      t j.castSucc ≤ v → v < t j.succ → dist (f u) (f v) < (1 / 2 : ℝ) ^ (m + 1))
    (ht_close : ∀ i : Fin (r + 2), |(t i : ℝ) - (s i : ℝ)| ≤ (1 / 2 : ℝ) ^ m)
    (hy_close : ∀ i : Fin (r + 2), dist (f (t i)) (y i) ≤ (1 / 2 : ℝ) ^ (m + 1))
    (hx_gm : ∀ u ≤ T + 1, dist (stepPathAt hs0 hsT hs_mono y u) (x u) ≤ (1 / 2 : ℝ) ^ m)
    {ε : ℝ} (hm_pow : (1 / 2 : ℝ) ^ m < ε / 4) : skorokhodCostAt x f T lam < ε := by
  have htd_le : timeDistortion lam T ≤ (1 / 2 : ℝ) ^ m := timeDistortion_le fun u _ ↦ by
    rw [hlam_coe]
    exact pwLinHalfLineAt_sub_self_abs_le (by simp [ht0])
      (fun _ _ h ↦ NNReal.coe_lt_coe.mpr (ht_mono h))
      (by simp [hs0]) (fun i ↦ by simpa [abs_sub_comm] using ht_close i) (NNReal.coe_nonneg u)
  have hsup_le : distSupAt x f lam T ≤ (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ m := by
    refine distSupAt_le fun u huT ↦ ?_
    have hlam_u_le : lam u ≤ T + 1 := NNReal.coe_le_coe.mp (by
      have htd_u := (abs_coe_sub_le_timeDistortion lam huT).trans htd_le
      rw [NNReal.coe_add, NNReal.coe_one]
      have hu_coe : (u : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr huT
      have hp1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith [(abs_le.mp htd_u).2])
    have hu_lt_last : u < t (Fin.last (r + 1)) := by
      have hm1_le : (m : ℝ) ≤ (t (Fin.last (r + 1)) : ℝ) := by
        have := (abs_le.mp (ht_close (Fin.last (r + 1)))).1
        have htstar : ((m + 1 : ℕ) : ℝ) ≤ (s (Fin.last (r + 1)) : ℝ) := by
          rw [hsT]; exact (NNReal.coe_natCast (m + 1)).symm.trans_le (NNReal.coe_le_coe.mpr hTstar)
        have hp1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        push_cast at htstar; linarith
      exact huT.trans_lt (NNReal.coe_lt_coe.mp (hT_lt.trans_le hm1_le))
    rcases exists_mem_Ico_of_partAt ht0 rfl hu_lt_last with ⟨j, hj1, hj2⟩
    have hmaps := pwLinHalfLineAt_maps_Ico (fun _ _ h ↦ NNReal.coe_lt_coe.mpr (ht_mono h))
      (fun _ _ h ↦ NNReal.coe_lt_coe.mpr (hs_mono h)) (by simp [hs0]) j
      (NNReal.coe_le_coe.mpr hj1) (NNReal.coe_lt_coe.mpr hj2)
    rw [← hlam_coe u] at hmaps
    have hgm_eq : stepPathAt hs0 hsT hs_mono y (lam u) = y j.castSucc := by
      change y (partIdxAt s (lam u)) = y j.castSucc
      rw [partIdxAt_eq_of_mem_Ico hs_mono j
        (NNReal.coe_le_coe.mp hmaps.1) (NNReal.coe_lt_coe.mp hmaps.2)]
    have hosc := ht_osc j (t j.castSucc) u le_rfl (ht_mono j.castSucc_lt_succ) hj1 hj2
    have hx_gm_u := dist_comm (x (lam u)) (stepPathAt hs0 hsT hs_mono y (lam u)) ▸
      hx_gm (lam u) hlam_u_le
    have hgm_f_u : dist (stepPathAt hs0 hsT hs_mono y (lam u)) (f u) ≤ (1 / 2 : ℝ) ^ m := by
      rw [hgm_eq]
      linarith [dist_triangle (y j.castSucc) (f (t j.castSucc)) (f u),
        dist_comm (y j.castSucc) (f (t j.castSucc)), hy_close j.castSucc,
        show (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m by ring]
    linarith [dist_triangle (x (lam u)) (stepPathAt hs0 hsT hs_mono y (lam u)) (f u)]
  have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
  rw [skorokhodCostAt_lt_iff]; exact ⟨htd_le.trans_lt (by linarith), hsup_le.trans_lt (by linarith)⟩

private lemma isSeqCompact_of_compact_eval_and_exists_stepModulus {E : Type*} [MetricSpace E]
    (K : ℕ → Set E) (hK : ∀ N : ℕ, IsCompact (K N)) (δ : ℕ → ℕ → ℝ) (hδ : ∀ N k : ℕ, 0 < δ N k)
    {fn : ℕ → SkorokhodSpace E}
    (hfn : ∀ n : ℕ, ∀ N : ℕ, (∀ t ≤ (N : ℝ≥0), fn n t ∈ K N) ∧
      ∀ k : ℕ, ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
        skorokhodStepModulusAt (fn n) T (δ N k) ≤ 1 / ((k : ℝ) + 1)) :
    ∃ x : SkorokhodSpace E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fn ∘ φ) atTop (𝓝 x) := by
  classical
  have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose km hkm using fun m : ℕ ↦ ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1)))).exists
  let δm : ℕ → ℝ := fun m ↦ min (δ (m + 1) (km m)) (1 / 4)
  have hδm_pos : ∀ m, 0 < δm m := fun m ↦ lt_min (hδ (m + 1) (km m)) (by norm_num)
  obtain ⟨φ, hφ_mono, hφ_P⟩ := exists_subseq_diag
    (fun m ψ _ ↦ levelStepProp_extract K hK δ hfn hkm hδm_pos
      (fun k ↦ min_le_left _ _) (fun k ↦ min_le_right _ _) m ψ)
    (by rintro m ψ ρ hρ ⟨r, Tstar, s, y, t, hT1, hT2, hs0, hsT, hsmono, hsgap, hymem, htprop,
          hstend, hytend⟩
        exact ⟨r, Tstar, s, y, fun n ↦ t (ρ n), hT1, hT2, hs0, hsT, hsmono, hsgap, hymem,
          fun n ↦ htprop (ρ n), fun i ↦ (hstend i).comp hρ.tendsto_atTop,
          fun i ↦ (hytend i).comp hρ.tendsto_atTop⟩)
  choose rm Tstarm sm ym tm hTm1 hTm2 hsm0 hsmT hsm_mono hsm_gap hym_mem htm_prop htm_tend
    hym_tend using hφ_P
  let gm : ℕ → SkorokhodSpace E := fun m ↦ stepPathAt (hsm0 m) (hsmT m) (hsm_mono m) (ym m)
  have hgm_cauchy : ∀ (T : ℝ≥0) (m₁ m₂ : ℕ), T < ((m₁ + 1 : ℕ) : ℝ≥0) →
      T < ((m₂ + 1 : ℕ) : ℝ≥0) → ∀ t ≤ T,
      dist (gm m₁ t) (gm m₂ t) ≤ (1 / 2 : ℝ) ^ m₁ + (1 / 2 : ℝ) ^ m₂ := fun _ _ _ hm₁ hm₂ _ ht ↦
    stepLimit_cauchy_on_Iic hTm1 hsm0 hsmT hsm_mono
      (fun m n ↦ ⟨(htm_prop m n).1, (htm_prop m n).2.1, (htm_prop m n).2.2.1,
        fun j ↦ (hδm_pos m).trans ((htm_prop m n).2.2.2.1 j), (htm_prop m n).2.2.2.2⟩)
      htm_tend hym_tend hm₁ hm₂ ht
  have hgm_mem_K : ∀ (m₀ m : ℕ), m₀ ≤ m → ∀ t < ((m₀ + 1 : ℕ) : ℝ≥0),
      gm m t ∈ K (m₀ + 1) := by
    intro m₀ m hm t ht
    rcases exists_mem_Ico_of_partAt (hsm0 m) (hsmT m)
      (ht.trans_le ((Nat.cast_le.mpr (by omega : m₀ + 1 ≤ m + 1)).trans (hTm1 m))) with
      ⟨j, hj1, hj2⟩
    change ym m (partIdxAt (sm m) t) ∈ K (m₀ + 1)
    rw [partIdxAt_eq_of_mem_Ico (hsm_mono m) j hj1 hj2]
    refine (hK (m₀ + 1)).isClosed.mem_of_tendsto (hym_tend m j.castSucc) ?_
    filter_upwards [(htm_tend m j.castSucc).eventually
      (Iio_mem_nhds (NNReal.coe_lt_coe.mpr (hj1.trans_lt ht)))] with n hn
    exact (hfn (φ (m + 1 + n)) (m₀ + 1)).1 (tm m n j.castSucc) (NNReal.coe_le_coe.mp hn.le)
  have hex_lim : ∀ t : ℝ≥0, ∃ z : E, ∀ m : ℕ, t < ((m + 1 : ℕ) : ℝ≥0) →
      dist z (gm m t) ≤ (1 / 2 : ℝ) ^ m := fun t ↦ by
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (t : ℝ)
    have hm₀' : t < ((m₀ + 1 : ℕ) : ℝ≥0) := NNReal.coe_lt_coe.mp (by push_cast; linarith)
    have hcauchy : CauchySeq (fun k : ℕ ↦ gm (m₀ + k) t) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := (hpow0.eventually (Iio_mem_nhds
        (by linarith : 0 < ε / 2))).exists_forall_of_atTop
      refine ⟨N, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
      have hle := hgm_cauchy t (m₀ + k₁) (m₀ + k₂)
        (hm₀'.trans_le (Nat.cast_le.mpr (by omega)))
        (hm₀'.trans_le (Nat.cast_le.mpr (by omega))) t le_rfl
      have hp1 : (1 / 2 : ℝ) ^ (m₀ + k₁) ≤ (1 / 2 : ℝ) ^ k₁ :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      have hp2 : (1 / 2 : ℝ) ^ (m₀ + k₂) ≤ (1 / 2 : ℝ) ^ k₂ :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith [hN k₁ hk₁, hN k₂ hk₂]
    obtain ⟨z, _, ψ, hψ_mono, hz_sub⟩ :=
      (hK (m₀ + 1)).tendsto_subseq fun k ↦ hgm_mem_K m₀ (m₀ + k) (by omega) t hm₀'
    have hzk := tendsto_nhds_of_cauchySeq_of_subseq hcauchy hψ_mono.tendsto_atTop hz_sub
    refine ⟨z, fun m hm ↦ le_of_tendsto_of_tendsto (hzk.dist tendsto_const_nhds) ?_
      (Eventually.of_forall fun k ↦ hgm_cauchy t (m₀ + k) m
        (hm₀'.trans_le (Nat.cast_le.mpr (by omega))) hm t le_rfl)⟩
    simpa only [zero_add] using
      (((hpow0.comp (tendsto_add_atTop_nat m₀)).add tendsto_const_nhds).congr fun k ↦ by
        simp [add_comm] : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (m₀ + k) + (1 / 2 : ℝ) ^ m) atTop
        (𝓝 (0 + (1 / 2 : ℝ) ^ m)))
  choose xfun hxfun using hex_lim
  let x : SkorokhodSpace E := ⟨xfun, isCadlag_of_uniformOn_Iic_pow_half fun T ↦ by
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (T : ℝ)
    have hm₀' : T < ((m₀ + 1 : ℕ) : ℝ≥0) := NNReal.coe_lt_coe.mp (by push_cast; linarith)
    exact ⟨K (m₀ + 1), m₀, hK (m₀ + 1),
      fun m hm t ht ↦ hgm_mem_K m₀ m hm t (ht.trans_lt hm₀'),
      fun m hm t ht ↦ hxfun t m ((ht.trans_lt hm₀').trans_le (Nat.cast_le.mpr (by omega)))⟩⟩
  refine ⟨x, φ, hφ_mono, tendsto_iff_forall_skorokhodCostAt.mpr fun T ε hε ↦ ?_⟩
  obtain ⟨m, hmT, hm_pow⟩ := (((eventually_gt_atTop (⌊(T : ℝ)⌋₊ + 1)).and
    (hpow0.eventually (Iio_mem_nhds (by linarith : 0 < ε / 4))))).exists
  have hmT' : ((⌊(T : ℝ)⌋₊ + 1 : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hmT
  have hT_lt_m : (T : ℝ) < (m : ℝ) := by
    have hfl := Nat.lt_floor_add_one (T : ℝ); push_cast at hmT' ⊢; linarith
  have hgm_x : ∀ t ≤ T + 1, dist (gm m t) (x t) ≤ (1 / 2 : ℝ) ^ m := fun t ht ↦ by
    rw [dist_comm]; refine hxfun t m (ht.trans_lt (NNReal.coe_lt_coe.mp ?_))
    rw [NNReal.coe_add, NNReal.coe_one]; push_cast; linarith
  obtain ⟨N, hN⟩ := ((eventually_all.mpr fun i ↦ ((htm_tend m i).eventually
    (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m))).mono fun p hp ↦ by
      simpa only [Metric.mem_ball, Real.dist_eq] using hp.le).and
    (eventually_all.mpr fun i ↦ ((hym_tend m i).eventually (Metric.ball_mem_nhds _
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1)))).mono fun p hp ↦ by
        simpa only [Metric.mem_ball] using hp.le)).exists_forall_of_atTop
  rw [eventually_atTop]; refine ⟨m + 1 + N, fun n hn ↦ ?_⟩
  let p : ℕ := n - (m + 1); have hnp : m + 1 + p = n := by omega
  rcases hN p (by omega) with ⟨htp, hyp⟩; rw [← hnp]
  exact ⟨pwLinearTimeChangeAt (htm_prop m p).1 (htm_prop m p).2.2.1 (hsm0 m) (hsm_mono m),
    stepPathAt_skorokhodCostAt_lt (hTm1 m) hT_lt_m (hsm0 m) (hsmT m) (hsm_mono m)
      (htm_prop m p).1 (htm_prop m p).2.2.1 _ (fun _ ↦ rfl)
      (htm_prop m p).2.2.2.2 htp hyp hgm_x hm_pow⟩

/-- **Variable-horizon Arzelà–Ascoli compactness criterion on $D([0, \infty), E)$**: for any metric
space `E`, compact sets `K : ℕ → Set E`, and positive gauges `δ : ℕ → ℕ → ℝ`, the closure of the
set of paths staying in `K N` on $[0, N]$ and having
`skorokhodStepModulusAt x T (δ N k) ≤ 1 / (k + 1)` for some `T ∈ [N, N + 1]` is compact in
`SkorokhodSpace E`. -/
theorem isCompact_closure_of_compact_eval_and_exists_stepModulus {E : Type*} [MetricSpace E]
    (K : ℕ → Set E) (hK : ∀ N : ℕ, IsCompact (K N)) (δ : ℕ → ℕ → ℝ) (hδ : ∀ N k : ℕ, 0 < δ N k) :
    IsCompact (closure {x : SkorokhodSpace E | ∀ N : ℕ,
      (∀ t ≤ (N : ℝ≥0), x t ∈ K N) ∧
        ∀ k : ℕ, ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
          skorokhodStepModulusAt x T (δ N k) ≤ 1 / ((k : ℝ) + 1)}) := by
  let A : Set (SkorokhodSpace E) := {x : SkorokhodSpace E | ∀ N : ℕ,
    (∀ t ≤ (N : ℝ≥0), x t ∈ K N) ∧
      ∀ k : ℕ, ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
        skorokhodStepModulusAt x T (δ N k) ≤ 1 / ((k : ℝ) + 1)}
  change IsCompact (closure A)
  let : MetricSpace (SkorokhodSpace E) :=
    TopologicalSpace.metrizableSpaceMetric (SkorokhodSpace E)
  rw [isCompact_iff_isSeqCompact]; intro zn hzn
  choose fn hfn_A hfn_dist using fun n : ℕ ↦
    Metric.mem_closure_iff.mp (hzn n) (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨x, φ, hφ_mono, hx_tend⟩ :=
    isSeqCompact_of_compact_eval_and_exists_stepModulus K hK δ hδ hfn_A
  refine ⟨x, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, φ, hφ_mono,
    tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  · obtain ⟨n, hn⟩ := ((tendsto_iff_dist_tendsto_zero.mp hx_tend).eventually
      (Iio_mem_nhds hε)).exists
    exact ⟨fn (φ n), hfn_A (φ n), by simpa only [dist_comm, Function.comp_apply] using hn⟩
  · refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦
      (dist_triangle (zn (φ n)) (fn (φ n)) x).trans (add_le_add_left
        ((hfn_dist (φ n)).le.trans (div_le_div_of_nonneg_left zero_le_one
          (by positivity : (0 : ℝ) < (n : ℝ) + 1)
          (by have := Nat.cast_le (α := ℝ).mpr (Nat.succ_le_succ (hφ_mono.id_le n))
              push_cast at this; exact this))) _)) ?_
    simpa only [add_zero, Function.comp_apply] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
        (tendsto_iff_dist_tendsto_zero.mp hx_tend)

/-- **Fixed-horizon closure Arzelà–Ascoli compactness criterion on $D([0, \infty), E)$**: the
closure of the set of paths staying in `K N` on $[0, N]$ with
`skorokhodStepModulusAt x N (δ N k) ≤ 1 / (k + 1)` is compact in `SkorokhodSpace E`. -/
theorem isCompact_closure_of_compact_eval_and_stepModulus {E : Type*} [MetricSpace E]
    (K : ℕ → Set E) (hK : ∀ N : ℕ, IsCompact (K N)) (δ : ℕ → ℕ → ℝ) (hδ : ∀ N k : ℕ, 0 < δ N k) :
    IsCompact (closure {x : SkorokhodSpace E | ∀ N : ℕ,
      (∀ t ≤ (N : ℝ≥0), x t ∈ K N) ∧
        ∀ k : ℕ, skorokhodStepModulusAt x (N : ℝ≥0) (δ N k) ≤ 1 / ((k : ℝ) + 1)}) :=
  (isCompact_closure_of_compact_eval_and_exists_stepModulus K hK δ hδ).of_isClosed_subset
    isClosed_closure (closure_mono fun _ hx N ↦
      ⟨(hx N).1, fun k ↦ ⟨(N : ℝ≥0), Set.left_mem_Icc.mpr le_self_add, (hx N).2 k⟩⟩)

/-- **Arzelà–Ascoli compactness criterion on $D([0, \infty), E)$**: for any metric space `E`,
compact sets `K : ℕ → Set E`, and positive gauges `δ : ℕ → ℕ → ℝ`, any closed subset
`A ⊆ SkorokhodSpace E` whose elements stay in `K N` on $[0, N]$ and satisfy
`skorokhodStepModulusAt x N (δ N k) ≤ 1 / (k + 1)` is compact in `SkorokhodSpace E`. -/
theorem isCompact_of_compact_eval_and_stepModulus {E : Type*} [MetricSpace E]
    {A : Set (SkorokhodSpace E)} (hA_closed : IsClosed A)
    (K : ℕ → Set E) (hK : ∀ N : ℕ, IsCompact (K N)) (δ : ℕ → ℕ → ℝ) (hδ : ∀ N k : ℕ, 0 < δ N k)
    (hA : ∀ x ∈ A, ∀ N : ℕ, (∀ t ≤ (N : ℝ≥0), x t ∈ K N) ∧
      ∀ k : ℕ, skorokhodStepModulusAt x (N : ℝ≥0) (δ N k) ≤ 1 / ((k : ℝ) + 1)) :
    IsCompact A :=
  (isCompact_closure_of_compact_eval_and_stepModulus K hK δ hδ).of_isClosed_subset hA_closed
    fun x hx ↦ subset_closure (hA x hx)

/-- **Prokhorov tightness criterion on $D([0, \infty), E)$**: a family $S$ of measures on
`SkorokhodSpace E` is tight if for every $\eta > 0$ there exist compact sets $K_N \subseteq E$ and
positive gauges $\delta_{N, k} > 0$ such that the complement of the good modulus event has
$\mu$-measure at most $\eta$ uniformly for $\mu \in S$. -/
theorem isTightMeasureSet_of_compact_eval_and_exists_stepModulus {E : Type*} [MetricSpace E]
    {S : Set (Measure (SkorokhodSpace E))}
    (h : ∀ η : ℝ≥0∞, 0 < η → ∃ (K : ℕ → Set E) (δ : ℕ → ℕ → ℝ),
      (∀ N : ℕ, IsCompact (K N)) ∧ (∀ N k : ℕ, 0 < δ N k) ∧
      ∀ μ ∈ S, μ {x : SkorokhodSpace E | ∀ N : ℕ,
        (∀ t ≤ (N : ℝ≥0), x t ∈ K N) ∧
          ∀ k : ℕ, ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
            skorokhodStepModulusAt x T (δ N k) ≤ 1 / ((k : ℝ) + 1)}ᶜ ≤ η) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro η hη
  rcases h η hη with ⟨K, δ, hK, hδ, hμ_le⟩
  let A : Set (SkorokhodSpace E) := {x : SkorokhodSpace E | ∀ N : ℕ,
    (∀ t ≤ (N : ℝ≥0), x t ∈ K N) ∧
      ∀ k : ℕ, ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
        skorokhodStepModulusAt x T (δ N k) ≤ 1 / ((k : ℝ) + 1)}
  exact ⟨closure A, isCompact_closure_of_compact_eval_and_exists_stepModulus K hK δ hδ,
    fun μ hμ ↦ (measure_mono (compl_subset_compl.mpr subset_closure)).trans (hμ_le μ hμ)⟩

end ArzelaAscoli

end ProbabilityTheory.SkorokhodSpace
