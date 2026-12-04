module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Normed.Module.Basic

/-!
# Ball-Cover Hausdorff Premeasure and Measure

This module formalizes the open-ball Hausdorff premeasure $\mathcal{B}_\delta^s(F)$
(`Metric.hausdorffBallPreMeasure`) and ball-cover Hausdorff measure $\mathcal{B}^s(F)$
(`Metric.hausdorffBallMeasure`) in the sense of Falconer (1990, Section 2.4) on arbitrary
pseudometric and metric spaces $(X, d)$, together with their two-sided comparability with
Mathlib's diameter-based Hausdorff measure `MeasureTheory.Measure.hausdorffMeasure` ($\muH[d]$)
and Hausdorff dimension `dimH`.

In `Metric.hausdorffBallPreMeasure δ d F`, coverings are countable sequences `t : ℕ → Set X`
satisfying `F ⊆ ⋃ n, t n`, `ediam (t n) ≤ δ`, and the ball-cover condition that every nonempty
`t n` is a positive-radius open ball `Metric.ball x r` (`0 < r`). Allowing `t n = ∅` accommodates
`F = ∅` and finite covers without special-casing empty sets. Every admissible ball cover is
immediately an admissible cover for `MeasureTheory.Measure.hausdorffMeasure`, giving
`μH[d] F ≤ Metric.hausdorffBallMeasure d F` for all `d : ℝ`; conversely, enclosing any nonempty
set of diameter at most $\delta/3$ in a ball of radius $\frac{3}{2}\,\mathrm{diam}(E)$ (plus a
summable $\varepsilon 2^{-(n+1)}$ tolerance on zero-diameter nonempty sets when $d > 0$) yields
`Metric.hausdorffBallMeasure d F ≤ (3 : ℝ≥0∞) ^ d * μH[d] F` for all $d \ge 0$.

## Main declarations

- `Metric.hausdorffBallPreMeasure`, `Metric.hausdorffBallPreMeasure_def`,
  `Metric.hausdorffBallPreMeasure_apply`, `Metric.hausdorffBallPreMeasure_empty`,
  `Metric.hausdorffBallPreMeasure_mono_set`, `Metric.hausdorffBallPreMeasure_antitone_radius`,
  `Metric.hausdorffBallPreMeasure_le_of_ball_cover`,
  `Metric.hausdorffBallPreMeasure_le_sum_ball`,
  `Metric.hausdorffBallPreMeasure_iUnion_nat_le`, `Metric.hausdorffBallPreMeasure_union_le`:
  ball-cover Hausdorff premeasure and basic monotonicity, covering, and subadditivity properties.
- `Metric.hausdorffBallMeasure`, `Metric.hausdorffBallMeasure_def`,
  `Metric.hausdorffBallMeasure_apply`, `Metric.tendsto_hausdorffBallPreMeasure`,
  `Metric.hausdorffBallMeasure_empty`, `Metric.hausdorffBallMeasure_mono`,
  `Metric.hausdorffBallMeasure_iUnion_nat_le`, `Metric.hausdorffBallMeasure_union_le`,
  `Metric.hausdorffBallMeasure_zero_singleton`,
  `Metric.one_le_hausdorffBallMeasure_zero_of_nonempty`,
  `Metric.hausdorffBallMeasure_singleton_of_pos`, `Metric.hausdorffBallMeasure_countable_pos`,
  `Metric.hausdorffBallMeasure_finite_pos`: ball-cover Hausdorff measure and null/atom evaluations.
- `Metric.hausdorffMeasure_le_hausdorffBallMeasure`,
  `Metric.hausdorffBallPreMeasure_le_mul_hausdorffMeasure`,
  `Metric.hausdorffBallMeasure_le_mul_hausdorffMeasure`,
  `Metric.hausdorffBallMeasure_eq_zero_iff`, `Metric.hausdorffBallMeasure_eq_top_iff`,
  `Metric.hausdorffBallMeasure_anti_dim`, `Metric.dimH_eq_iInf_hausdorffBallMeasure`:
  two-sided comparison with `μH[d]` and characterization of `dimH`.
- `Metric.ediam_ball_eq`, `Metric.ediam_ball_pos`, `Metric.diam_ball_pos`,
  `Metric.hausdorffBallPreMeasure_eq_iInf_ediam_pos_of_forall`,
  `Metric.hausdorffBallPreMeasure_eq_iInf_ediam_pos`: positive-diameter open-ball characterization
  in real normed spaces.
- `Metric.hausdorffBallMeasure_one_Icc_zero_one`, `Metric.hausdorffBallMeasure_Icc_zero_one`,
  `Metric.hausdorffBallMeasure_Icc_zero_one_of_one_lt`,
  `Metric.hausdorffBallMeasure_Icc_zero_one_of_lt_one`:
  exact evaluations on $[0, 1] \subseteq \mathbb{R}$.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Metric

/-! ### Ball-Cover Hausdorff Premeasure -/

section PreMeasure

variable {X : Type*} [PseudoMetricSpace X]

/-- The $\delta$-scale open-ball Hausdorff premeasure $\mathcal{B}_\delta^d(F)$ of a subset
$F \subseteq X$ in a pseudometric space, defined as the infimum of
$\sum_{n} \mathrm{diam}(B_n)^d$ over countable coverings $(B_n)_{n \in \mathbb{N}}$ of $F$
such that $\mathrm{ediam}(B_n) \le \delta$ and every nonempty $B_n$ is a positive-radius open
ball `Metric.ball x r`. -/
noncomputable def hausdorffBallPreMeasure (δ : ℝ≥0∞) (d : ℝ) (F : Set X) : ℝ≥0∞ :=
  ⨅ (t : ℕ → Set X) (_ : F ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ δ)
    (_ : ∀ n, (t n).Nonempty → ∃ x : X, ∃ r : ℝ, 0 < r ∧ t n = ball x r),
    ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d

/-- Function-level definitional unfolding of `Metric.hausdorffBallPreMeasure`. -/
theorem hausdorffBallPreMeasure_def (δ : ℝ≥0∞) (d : ℝ) :
    (hausdorffBallPreMeasure δ d : Set X → ℝ≥0∞) = fun F ↦
      ⨅ (t : ℕ → Set X) (_ : F ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ δ)
        (_ : ∀ n, (t n).Nonempty → ∃ x : X, ∃ r : ℝ, 0 < r ∧ t n = ball x r),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d := by
  unfold hausdorffBallPreMeasure
  rfl

/-- Pointwise definitional formula for `Metric.hausdorffBallPreMeasure`. -/
theorem hausdorffBallPreMeasure_apply (δ : ℝ≥0∞) (d : ℝ) (F : Set X) :
    hausdorffBallPreMeasure δ d F =
      ⨅ (t : ℕ → Set X) (_ : F ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ δ)
        (_ : ∀ n, (t n).Nonempty → ∃ x : X, ∃ r : ℝ, 0 < r ∧ t n = ball x r),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d := by
  unfold hausdorffBallPreMeasure
  rfl

private lemma ediam_ball_le_two_mul_ofReal (x : X) (r : ℝ) :
    ediam (ball x r) ≤ 2 * ENNReal.ofReal r := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.mpr hr]
  · refine ediam_le_of_forall_dist_le (C := 2 * r) ?_ |>.trans ?_
    · intro a ha b hb
      have hax : dist a x < r := mem_ball.mp ha
      have hbx : dist b x < r := mem_ball.mp hb
      linarith [dist_triangle_right a b x]
    · rw [two_mul, ENNReal.ofReal_add hr.le hr.le, ← two_mul]

/-- The ball-cover Hausdorff premeasure of the empty set vanishes for all scales and
exponents. -/
@[simp]
theorem hausdorffBallPreMeasure_empty (δ : ℝ≥0∞) (d : ℝ) :
    hausdorffBallPreMeasure δ d (∅ : Set X) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [hausdorffBallPreMeasure_apply]
  refine (iInf₂_le (fun _ ↦ (∅ : Set X)) (Set.empty_subset _)).trans ?_
  refine (iInf₂_le (fun _ ↦ by simp only [ediam_empty, zero_le])
    (fun _ h ↦ absurd h Set.not_nonempty_empty)).trans_eq ?_
  simp

/-- Monotonicity of `Metric.hausdorffBallPreMeasure` with respect to set inclusion. -/
@[gcongr, mono]
theorem hausdorffBallPreMeasure_mono_set (δ : ℝ≥0∞) (d : ℝ) {F₁ F₂ : Set X} (h : F₁ ⊆ F₂) :
    hausdorffBallPreMeasure δ d F₁ ≤ hausdorffBallPreMeasure δ d F₂ := by
  rw [hausdorffBallPreMeasure_apply, hausdorffBallPreMeasure_apply]
  exact le_iInf₂ fun t hcov ↦ le_iInf₂ fun hdiam hball ↦
    iInf₂_le_of_le t (h.trans hcov) (iInf₂_le_of_le hdiam hball le_rfl)

/-- Antitonicity of `Metric.hausdorffBallPreMeasure` with respect to the scale bound $\delta$. -/
theorem hausdorffBallPreMeasure_antitone_radius {δ₁ δ₂ : ℝ≥0∞} (hδ : δ₁ ≤ δ₂) (d : ℝ)
    (F : Set X) :
    hausdorffBallPreMeasure δ₂ d F ≤ hausdorffBallPreMeasure δ₁ d F := by
  rw [hausdorffBallPreMeasure_apply, hausdorffBallPreMeasure_apply]
  exact le_iInf₂ fun t hcov ↦ le_iInf₂ fun hdiam hball ↦
    iInf₂_le_of_le t hcov (iInf₂_le_of_le (fun n ↦ (hdiam n).trans hδ) hball le_rfl)

/-- Any countable admissible ball cover gives an upper bound on `Metric.hausdorffBallPreMeasure`. -/
theorem hausdorffBallPreMeasure_le_of_ball_cover {δ : ℝ≥0∞} {d : ℝ} {F : Set X} {t : ℕ → Set X}
    (hcov : F ⊆ ⋃ n, t n) (hdiam : ∀ n, ediam (t n) ≤ δ)
    (hball : ∀ n, (t n).Nonempty → ∃ x : X, ∃ r : ℝ, 0 < r ∧ t n = ball x r) :
    hausdorffBallPreMeasure δ d F ≤ ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d := by
  rw [hausdorffBallPreMeasure_apply]
  exact iInf₂_le_of_le t hcov (iInf₂_le_of_le hdiam hball le_rfl)

/-- Any finite cover of $F$ by positive-radius open balls of extended diameter at most $\delta$
bounds `Metric.hausdorffBallPreMeasure δ d F` by the finite sum of their $d$-th powers. -/
theorem hausdorffBallPreMeasure_le_sum_ball {ι : Type*} (s : Finset ι) {δ : ℝ≥0∞} {d : ℝ}
    {F : Set X} {x : ι → X} {r : ι → ℝ} (hr : ∀ i ∈ s, 0 < r i)
    (hdiam : ∀ i ∈ s, ediam (ball (x i) (r i)) ≤ δ)
    (hcov : F ⊆ ⋃ i ∈ s, ball (x i) (r i)) :
    hausdorffBallPreMeasure δ d F ≤ ∑ i ∈ s, ediam (ball (x i) (r i)) ^ d := by
  classical
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  let t : ℕ → Set X := fun n ↦
    if hn : n < s.card then ball (x (e ⟨n, hn⟩)) (r (e ⟨n, hn⟩)) else ∅
  have ht_cov : F ⊆ ⋃ n, t n := fun y hy ↦ by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hcov hy)
    let k : Fin s.card := e.symm ⟨i, hi⟩
    refine mem_iUnion.mpr ⟨k.1, ?_⟩
    simpa [t, k.2, k] using hyi
  have ht_diam : ∀ n, ediam (t n) ≤ δ := fun n ↦ by
    dsimp only [t]
    split_ifs with hn
    · exact hdiam _ (e ⟨n, hn⟩).2
    · simp
  have ht_ball : ∀ n, (t n).Nonempty → ∃ z : X, ∃ ρ : ℝ, 0 < ρ ∧ t n = ball z ρ := fun n htn ↦ by
    dsimp only [t] at htn ⊢
    split_ifs at htn ⊢ with hn
    · exact ⟨x (e ⟨n, hn⟩), r (e ⟨n, hn⟩), hr _ (e ⟨n, hn⟩).2, rfl⟩
    · exact False.elim (Set.not_nonempty_empty htn)
  refine (hausdorffBallPreMeasure_le_of_ball_cover ht_cov ht_diam ht_ball).trans ?_
  have hzero : ∀ n ∉ Finset.range s.card, (⨆ _ : (t n).Nonempty, ediam (t n) ^ d) = 0 := by
    intro n hn
    have hge : ¬n < s.card := by simpa [Finset.mem_range] using hn
    simp [t, hge]
  rw [tsum_eq_sum hzero]
  calc
    ∑ n ∈ Finset.range s.card, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d
      = ∑ k : Fin s.card,
          ⨆ _ : (t k.1).Nonempty, ediam (t k.1) ^ d := by
          rw [Finset.sum_range]
    _ ≤ ∑ k : Fin s.card, ediam (ball (x (e k)) (r (e k))) ^ d := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simp only [t, k.2, ↓reduceDIte]
          exact iSup_le fun _ ↦ le_rfl
    _ = ∑ i : s, ediam (ball (x i) (r i)) ^ d :=
          Fintype.sum_equiv e _ (fun i ↦ ediam (ball (x i) (r i)) ^ d) fun _ ↦ rfl
    _ = ∑ i ∈ s, ediam (ball (x i) (r i)) ^ d :=
          Finset.sum_coe_sort s (fun i ↦ ediam (ball (x i) (r i)) ^ d)

/-- Countable subadditivity of `Metric.hausdorffBallPreMeasure` at a fixed scale $\delta$. -/
theorem hausdorffBallPreMeasure_iUnion_nat_le (δ : ℝ≥0∞) (d : ℝ) (F : ℕ → Set X) :
    hausdorffBallPreMeasure δ d (⋃ k, F k) ≤ ∑' k, hausdorffBallPreMeasure δ d (F k) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hsum_ne ↦ ?_
  obtain ⟨ε', hε'_pos, hε'_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr hε.ne') ℕ
  have hcover : ∀ k, ∃ t : ℕ → Set X,
      (F k ⊆ ⋃ n, t n) ∧ (∀ n, ediam (t n) ≤ δ) ∧
      (∀ n, (t n).Nonempty → ∃ x : X, ∃ r : ℝ, 0 < r ∧ t n = ball x r) ∧
      (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) ≤
        hausdorffBallPreMeasure δ d (F k) + ε' k := fun k ↦ by
    have hk_ne : hausdorffBallPreMeasure δ d (F k) ≠ ⊤ :=
      ne_top_of_le_ne_top hsum_ne.ne (le_tsum (fun m ↦ hausdorffBallPreMeasure δ d (F m)) k)
    have hlt : hausdorffBallPreMeasure δ d (F k) <
        hausdorffBallPreMeasure δ d (F k) + ε' k :=
      ENNReal.lt_add_right hk_ne (ENNReal.coe_ne_zero.mpr (hε'_pos k).ne')
    rw [hausdorffBallPreMeasure_apply] at hlt
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨t, hcov, hdiam, hball, hsum⟩ := hlt
    exact ⟨t, hcov, hdiam, hball, hsum.le⟩
  choose t hcov hdiam hball hsum using hcover
  let e := Nat.pairEquiv
  let t' : ℕ → Set X := fun m ↦ t (e.symm m).1 (e.symm m).2
  have ht'_cov : (⋃ k, F k) ⊆ ⋃ m, t' m := fun x hx ↦ by
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hcov k hxk)
    refine mem_iUnion.mpr ⟨e (k, n), ?_⟩
    simpa [t', Equiv.symm_apply_apply] using hxn
  have ht'_diam : ∀ m, ediam (t' m) ≤ δ := fun m ↦ hdiam _ _
  have ht'_ball : ∀ m, (t' m).Nonempty → ∃ x : X, ∃ r : ℝ, 0 < r ∧ t' m = ball x r :=
    fun m hm ↦ hball _ _ hm
  have hsum_eq :
      (∑' m, ⨆ _ : (t' m).Nonempty, ediam (t' m) ^ d) =
        ∑' k, ∑' n, ⨆ _ : (t k n).Nonempty, ediam (t k n) ^ d := by
    dsimp only [t']
    rw [e.symm.tsum_eq (fun p : ℕ × ℕ ↦ ⨆ _ : (t p.1 p.2).Nonempty, ediam (t p.1 p.2) ^ d)]
    exact tsum_prod' (f := fun p : ℕ × ℕ ↦ ⨆ _ : (t p.1 p.2).Nonempty, ediam (t p.1 p.2) ^ d)
  calc
    hausdorffBallPreMeasure δ d (⋃ k, F k)
      ≤ ∑' m, ⨆ _ : (t' m).Nonempty, ediam (t' m) ^ d :=
          hausdorffBallPreMeasure_le_of_ball_cover ht'_cov ht'_diam ht'_ball
    _ = ∑' k, ∑' n, ⨆ _ : (t k n).Nonempty, ediam (t k n) ^ d := hsum_eq
    _ ≤ ∑' k, (hausdorffBallPreMeasure δ d (F k) + ε' k) := tsum_le_tsum hsum
    _ = (∑' k, hausdorffBallPreMeasure δ d (F k)) + ∑' k, (ε' k : ℝ≥0∞) := tsum_add
    _ ≤ (∑' k, hausdorffBallPreMeasure δ d (F k)) + ε := by gcongr

/-- Binary subadditivity of `Metric.hausdorffBallPreMeasure` at a fixed scale $\delta$. -/
theorem hausdorffBallPreMeasure_union_le (δ : ℝ≥0∞) (d : ℝ) (F₁ F₂ : Set X) :
    hausdorffBallPreMeasure δ d (F₁ ∪ F₂) ≤
      hausdorffBallPreMeasure δ d F₁ + hausdorffBallPreMeasure δ d F₂ := by
  let S : ℕ → Set X := fun n ↦ match n with | 0 => F₁ | 1 => F₂ | _ + 2 => ∅
  have hU : F₁ ∪ F₂ = ⋃ n, S n := by
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hx | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
    · rintro ⟨n, hn⟩
      rcases n with _ | _ | n
      · exact Or.inl hn
      · exact Or.inr hn
      · exact False.elim hn
  rw [hU]
  refine (hausdorffBallPreMeasure_iUnion_nat_le δ d S).trans ?_
  have hsum : (∑' n, hausdorffBallPreMeasure δ d (S n)) =
      hausdorffBallPreMeasure δ d F₁ + hausdorffBallPreMeasure δ d F₂ := by
    have hzero : ∀ n ∉ ({0, 1} : Finset ℕ), hausdorffBallPreMeasure δ d (S n) = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rcases n with _ | _ | n
      · exact absurd rfl hn.1
      · exact absurd rfl hn.2
      · simp [S]
    rw [tsum_eq_sum hzero]
    simp [S]
  exact hsum.le

end PreMeasure

/-! ### Ball-Cover Hausdorff Measure -/

section Measure

variable {X : Type*} [PseudoMetricSpace X]

/-- The $d$-dimensional ball-cover Hausdorff measure $\mathcal{B}^d(F)$ of a subset $F \subseteq X$
in a pseudometric space, defined as the monotone supremum over $\delta > 0$ of the premeasures
`Metric.hausdorffBallPreMeasure δ d F`. -/
noncomputable def hausdorffBallMeasure (d : ℝ) (F : Set X) : ℝ≥0∞ :=
  ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), hausdorffBallPreMeasure δ d F

/-- Function-level definitional unfolding of `Metric.hausdorffBallMeasure`. -/
theorem hausdorffBallMeasure_def (d : ℝ) :
    (hausdorffBallMeasure d : Set X → ℝ≥0∞) = fun F ↦
      ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), hausdorffBallPreMeasure δ d F := by
  unfold hausdorffBallMeasure
  rfl

/-- Pointwise definitional formula for `Metric.hausdorffBallMeasure`. -/
theorem hausdorffBallMeasure_apply (d : ℝ) (F : Set X) :
    hausdorffBallMeasure d F =
      ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), hausdorffBallPreMeasure δ d F := by
  unfold hausdorffBallMeasure
  rfl

/-- Monotone-limit characterization: $\mathcal{B}_\delta^d(F) \to \mathcal{B}^d(F)$ as
$\delta \to 0^+$. -/
theorem tendsto_hausdorffBallPreMeasure (d : ℝ) (F : Set X) :
    Tendsto (fun δ : ℝ≥0∞ ↦ hausdorffBallPreMeasure δ d F) (𝓝[>] 0)
      (𝓝 (hausdorffBallMeasure d F)) := by
  rw [hausdorffBallMeasure_apply]
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · simp only [lt_iSup_iff] at ha
    obtain ⟨δ₀, hδ₀, haδ⟩ := ha
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    exact haδ.trans_le (hausdorffBallPreMeasure_antitone_radius hδ.2.le d F)
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact (le_iSup₂ (f := fun r (_ : 0 < r) ↦ hausdorffBallPreMeasure r d F) δ hδ).trans_lt hb

/-- The ball-cover Hausdorff measure of the empty set is zero. -/
@[simp]
theorem hausdorffBallMeasure_empty (d : ℝ) : hausdorffBallMeasure d (∅ : Set X) = 0 := by
  simp [hausdorffBallMeasure_apply]

/-- Monotonicity of `Metric.hausdorffBallMeasure` with respect to set inclusion. -/
@[gcongr, mono]
theorem hausdorffBallMeasure_mono (d : ℝ) {F₁ F₂ : Set X} (h : F₁ ⊆ F₂) :
    hausdorffBallMeasure d F₁ ≤ hausdorffBallMeasure d F₂ := by
  rw [hausdorffBallMeasure_apply, hausdorffBallMeasure_apply]
  exact iSup₂_mono fun δ _ ↦ hausdorffBallPreMeasure_mono_set δ d h

/-- Countable subadditivity of `Metric.hausdorffBallMeasure`. -/
theorem hausdorffBallMeasure_iUnion_nat_le (d : ℝ) (F : ℕ → Set X) :
    hausdorffBallMeasure d (⋃ k, F k) ≤ ∑' k, hausdorffBallMeasure d (F k) := by
  rw [hausdorffBallMeasure_apply]
  refine iSup₂_le fun δ hδ ↦ (hausdorffBallPreMeasure_iUnion_nat_le δ d F).trans ?_
  exact tsum_le_tsum fun k ↦
    le_iSup₂ (f := fun r (_ : 0 < r) ↦ hausdorffBallPreMeasure r d (F k)) δ hδ

/-- Binary subadditivity of `Metric.hausdorffBallMeasure`. -/
theorem hausdorffBallMeasure_union_le (d : ℝ) (F₁ F₂ : Set X) :
    hausdorffBallMeasure d (F₁ ∪ F₂) ≤ hausdorffBallMeasure d F₁ + hausdorffBallMeasure d F₂ := by
  rw [hausdorffBallMeasure_apply]
  refine iSup₂_le fun δ hδ ↦ (hausdorffBallPreMeasure_union_le δ d F₁ F₂).trans ?_
  exact add_le_add
    (le_iSup₂ (f := fun r (_ : 0 < r) ↦ hausdorffBallPreMeasure r d F₁) δ hδ)
    (le_iSup₂ (f := fun r (_ : 0 < r) ↦ hausdorffBallPreMeasure r d F₂) δ hδ)

/-- For any nonempty subset $F \subseteq X$, the $0$-dimensional ball-cover Hausdorff measure
satisfies $1 \le \mathcal{B}^0(F)$. -/
theorem one_le_hausdorffBallMeasure_zero_of_nonempty {F : Set X} (hF : F.Nonempty) :
    1 ≤ hausdorffBallMeasure 0 F := by
  rw [hausdorffBallMeasure_apply]
  refine le_iSup₂_of_le 1 zero_lt_one ?_
  rw [hausdorffBallPreMeasure_apply]
  refine le_iInf₂ fun t hcov ↦ le_iInf₂ fun _ _ ↦ ?_
  obtain ⟨x, hx⟩ := hF
  obtain ⟨n, hxn⟩ := mem_iUnion.mp (hcov hx)
  have hne : (t n).Nonempty := ⟨x, hxn⟩
  calc
    (1 : ℝ≥0∞) = ⨆ _ : (t n).Nonempty, ediam (t n) ^ (0 : ℝ) := by simp [hne]
    _ ≤ ∑' m, ⨆ _ : (t m).Nonempty, ediam (t m) ^ (0 : ℝ) :=
      le_tsum (fun m ↦ ⨆ _ : (t m).Nonempty, ediam (t m) ^ (0 : ℝ)) n

private lemma exists_pos_radius_two_mul_le {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ 2 * ENNReal.ofReal r ≤ δ := by
  by_cases htop : δ = ⊤
  · exact ⟨1, zero_lt_one, by simp [htop]⟩
  · refine ⟨δ.toReal / 4, div_pos (ENNReal.toReal_pos hδ.ne' htop) (by norm_num), ?_⟩
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    have hmul : 2 * (δ.toReal / 4) ≤ δ.toReal := by linarith [ENNReal.toReal_nonneg (a := δ)]
    exact (ENNReal.ofReal_le_ofReal hmul).trans (ENNReal.ofReal_toReal_le)

/-- Every singleton has $0$-dimensional ball-cover Hausdorff measure equal to $1$. -/
@[simp]
theorem hausdorffBallMeasure_zero_singleton (x : X) :
    hausdorffBallMeasure 0 ({x} : Set X) = 1 := by
  refine le_antisymm ?_ (one_le_hausdorffBallMeasure_zero_of_nonempty ⟨x, mem_singleton x⟩)
  rw [hausdorffBallMeasure_apply]
  refine iSup₂_le fun δ hδ ↦ ?_
  obtain ⟨r, hr, hdr⟩ := exists_pos_radius_two_mul_le hδ
  let s : Finset Unit := {()}
  have hcov : ({x} : Set X) ⊆ ⋃ _ ∈ s, ball x r := fun y hy ↦ by
    rcases mem_singleton_iff.mp hy with rfl
    exact mem_biUnion (Finset.mem_singleton_self ()) (mem_ball_self hr)
  have hle := hausdorffBallPreMeasure_le_sum_ball (d := (0 : ℝ)) s (x := fun _ ↦ x) (r := fun _ ↦ r)
    (fun _ _ ↦ hr) (fun _ _ ↦ (ediam_ball_le_two_mul_ofReal x r).trans hdr) hcov
  simpa [s] using hle

/-- Every singleton has $d$-dimensional ball-cover Hausdorff measure zero whenever $d > 0$. -/
theorem hausdorffBallMeasure_singleton_of_pos {d : ℝ} (hd : 0 < d) (x : X) :
    hausdorffBallMeasure d ({x} : Set X) = 0 := by
  rw [hausdorffBallMeasure_apply]
  refine le_antisymm (iSup₂_le fun δ hδ ↦ ?_) zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨r₀, hr₀, hdr₀⟩ := exists_pos_radius_two_mul_le hδ
  let r : ℝ := min r₀ (((ε : ℝ) ^ d⁻¹) / 2)
  have hr : 0 < r := lt_min hr₀ (div_pos (Real.rpow_pos_of_pos hε _) two_pos)
  have hdr : ediam (ball x r) ≤ δ :=
    (ediam_ball_le_two_mul_ofReal x r).trans
      ((mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (min_le_left _ _))
        zero_le_two).trans hdr₀)
  let s : Finset Unit := {()}
  have hcov : ({x} : Set X) ⊆ ⋃ _ ∈ s, ball x r := fun y hy ↦ by
    rcases mem_singleton_iff.mp hy with rfl
    exact mem_biUnion (Finset.mem_singleton_self ()) (mem_ball_self hr)
  have hle := hausdorffBallPreMeasure_le_sum_ball s (d := d) (x := fun _ ↦ x) (r := fun _ ↦ r)
    (fun _ _ ↦ hr) (fun _ _ ↦ hdr) hcov
  have hpow : ediam (ball x r) ^ d ≤ ε := by
    have h2r : 2 * r ≤ (ε : ℝ) ^ d⁻¹ := by
      calc
        2 * r ≤ 2 * (((ε : ℝ) ^ d⁻¹) / 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
        _ = (ε : ℝ) ^ d⁻¹ := by ring
    calc
      ediam (ball x r) ^ d ≤ (2 * ENNReal.ofReal r) ^ d :=
        ENNReal.rpow_le_rpow (ediam_ball_le_two_mul_ofReal x r) hd.le
      _ = ENNReal.ofReal (2 * r) ^ d := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
      _ ≤ ENNReal.ofReal ((ε : ℝ) ^ d⁻¹) ^ d :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h2r) hd.le
      _ = ENNReal.ofReal (((ε : ℝ) ^ d⁻¹) ^ d) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hd.le
      _ = ENNReal.ofReal ε := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne', Real.rpow_one]
      _ = ε := ENNReal.ofReal_coe_nnreal
  rw [Finset.sum_singleton] at hle
  exact (hle.trans hpow).trans (by simp)

/-- Every countable subset has $d$-dimensional ball-cover Hausdorff measure zero for $d > 0$. -/
theorem hausdorffBallMeasure_countable_pos {F : Set X} (hF : F.Countable) {d : ℝ} (hd : 0 < d) :
    hausdorffBallMeasure d F = 0 := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨f, rfl⟩ := hF.exists_eq_range hne
    have hU : range f = ⋃ n : ℕ, ({f n} : Set X) := by
      ext x
      simp [eq_comm]
    rw [hU, ← nonpos_iff_eq_zero]
    refine (hausdorffBallMeasure_iUnion_nat_le d fun n ↦ ({f n} : Set X)).trans ?_
    simp [hausdorffBallMeasure_singleton_of_pos hd]

/-- Every finite subset has $d$-dimensional ball-cover Hausdorff measure zero for $d > 0$. -/
theorem hausdorffBallMeasure_finite_pos {F : Set X} (hF : F.Finite) {d : ℝ} (hd : 0 < d) :
    hausdorffBallMeasure d F = 0 :=
  hausdorffBallMeasure_countable_pos hF.countable hd

end Measure

/-! ### Equivalence with `MeasureTheory.Measure.hausdorffMeasure` and `dimH` -/

section Equivalence

variable {X : Type*} [MetricSpace X]

/-- Mathlib's Hausdorff measure is bounded above by the ball-cover Hausdorff measure for every
exponent $d \in \mathbb{R}$. -/
theorem hausdorffMeasure_le_hausdorffBallMeasure [MeasurableSpace X] [BorelSpace X]
    (d : ℝ) (F : Set X) :
    μH[d] F ≤ hausdorffBallMeasure d F := by
  rw [Measure.hausdorffMeasure_apply, hausdorffBallMeasure_apply]
  refine iSup₂_mono fun δ _ ↦ ?_
  rw [hausdorffBallPreMeasure_apply]
  exact le_iInf₂ fun t hcov ↦ le_iInf₂ fun hdiam _ ↦
    iInf₂_le_of_le t hcov (iInf_le_of_le hdiam le_rfl)

private lemma tsum_inv_two_pow_succ : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1)) = 1 := by
  have hgeom : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) = 2 := by
    rw [ENNReal.tsum_geometric]
    norm_num
  have hshift : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1)) =
      (2⁻¹ : ℝ≥0∞) * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := by
    simp_rw [pow_succ']
    exact ENNReal.tsum_mul_left
  rw [hshift, hgeom]
  exact ENNReal.inv_mul_cancel two_ne_zero (by norm_num)

private lemma hausdorffBallPreMeasure_le_mul_iInf {δ : ℝ≥0∞} (hδ : 0 < δ) {d : ℝ} (hd : 0 ≤ d)
    (F : Set X) :
    hausdorffBallPreMeasure δ d F ≤
      (3 : ℝ≥0∞) ^ d *
        ⨅ (t : ℕ → Set X) (_ : F ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ min (δ / 3) 1),
          ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d := by
  classical
  let r : ℝ≥0∞ := min (δ / 3) 1
  have hr_pos : 0 < r := lt_min (ENNReal.div_pos hδ.ne' (by simp)) zero_lt_one
  have hr_top : r ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have hr_real : 0 < r.toReal := ENNReal.toReal_pos hr_pos.ne' hr_top
  have h3r : 3 * r ≤ δ := by
    calc
      3 * r ≤ 3 * (δ / 3) := mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le
      _ = δ := ENNReal.mul_div_cancel (by simp) (by simp)
  have h3d0 : (3 : ℝ≥0∞) ^ d ≠ 0 := (ENNReal.rpow_pos (by positivity) (by simp)).ne'
  have h3dt : (3 : ℝ≥0∞) ^ d ≠ ⊤ := by finiteness
  rw [ENNReal.mul_iInf_of_ne h3d0 h3dt]
  refine le_iInf fun t ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h3d0 h3dt]
  refine le_iInf fun hcov ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h3d0 h3dt]
  refine le_iInf fun hdiam ↦ ?_
  by_cases hsum_top : (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) = ⊤
  · rw [hsum_top, ENNReal.mul_top h3d0]
    exact le_top
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · let u : ℕ → Set X := fun n ↦
      if ht : (t n).Nonempty then
        if ediam (t n) = 0 then ball ht.some (r.toReal / 2)
        else ball ht.some ((3 / 2 : ℝ) * (ediam (t n)).toReal)
      else ∅
    have hu_cov : F ⊆ ⋃ n, u n := fun y hy ↦ by
      obtain ⟨n, hyn⟩ := mem_iUnion.mp (hcov hy)
      have ht : (t n).Nonempty := ⟨y, hyn⟩
      refine mem_iUnion.mpr ⟨n, ?_⟩
      by_cases h0 : ediam (t n) = 0
      · have hed : edist y ht.some = 0 :=
          le_antisymm (h0 ▸ edist_le_ediam_of_mem hyn ht.some_mem) zero_le
        have hdist : dist y ht.some = 0 := by simp [dist_edist, hed]
        simpa [u, ht, h0, hdist] using div_pos hr_real two_pos
      · have hne_top : ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top hr_top (hdiam n)
        have hpos : 0 < (ediam (t n)).toReal := ENNReal.toReal_pos h0 hne_top
        have hdist : dist y ht.some ≤ (ediam (t n)).toReal :=
          dist_le_diam_of_mem' hne_top hyn ht.some_mem
        have hlt : dist y ht.some < (3 / 2 : ℝ) * (ediam (t n)).toReal := by linarith
        simpa [u, ht, h0, mem_ball] using hlt
    have hu_diam : ∀ n, ediam (u n) ≤ δ := fun n ↦ by
      dsimp only [u]
      split_ifs with ht h0
      · calc
          ediam (ball ht.some (r.toReal / 2)) ≤ 2 * ENNReal.ofReal (r.toReal / 2) :=
            ediam_ball_le_two_mul_ofReal _ _
          _ = r := by
            rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
              mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal hr_top]
          _ ≤ 3 * r := le_mul_of_one_le_left zero_le (by norm_num)
          _ ≤ δ := h3r
      · have hne_top : ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top hr_top (hdiam n)
        calc
          ediam (ball ht.some ((3 / 2 : ℝ) * (ediam (t n)).toReal))
            ≤ 2 * ENNReal.ofReal ((3 / 2 : ℝ) * (ediam (t n)).toReal) :=
              ediam_ball_le_two_mul_ofReal _ _
          _ = 3 * ediam (t n) := by
              rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
              have h3 : (2 : ℝ) * ((3 / 2 : ℝ) * (ediam (t n)).toReal) =
                  3 * (ediam (t n)).toReal := by ring
              rw [h3, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hne_top]
              norm_num
          _ ≤ 3 * r := mul_le_mul_of_nonneg_left (hdiam n) zero_le
          _ ≤ δ := h3r
      · simp
    have hu_ball : ∀ n, (u n).Nonempty → ∃ x : X, ∃ ρ : ℝ, 0 < ρ ∧ u n = ball x ρ := by
      intro n hun
      dsimp only [u] at hun ⊢
      split_ifs at hun ⊢ with ht h0
      · exact ⟨ht.some, r.toReal / 2, div_pos hr_real two_pos, rfl⟩
      · have hne_top : ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top hr_top (hdiam n)
        have hpos : 0 < (ediam (t n)).toReal := ENNReal.toReal_pos h0 hne_top
        exact ⟨ht.some, (3 / 2 : ℝ) * (ediam (t n)).toReal, by positivity, rfl⟩
      · exact False.elim (Set.not_nonempty_empty hun)
    refine (hausdorffBallPreMeasure_le_of_ball_cover hu_cov hu_diam hu_ball).trans ?_
    simp only [ENNReal.rpow_zero, one_mul]
    refine tsum_le_tsum fun n ↦ ?_
    by_cases ht : (t n).Nonempty
    · have hun : (u n).Nonempty := by
        simp only [u, ht, ↓reduceDIte]
        split_ifs with h0
        · exact ⟨ht.some, mem_ball_self (div_pos hr_real two_pos)⟩
        · have hne_top : ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top hr_top (hdiam n)
          have hpos : 0 < (ediam (t n)).toReal := ENNReal.toReal_pos h0 hne_top
          exact ⟨ht.some, mem_ball_self (by positivity)⟩
      rw [ciSup_pos hun, ciSup_pos ht]
    · have hu0 : ¬(u n).Nonempty := by simp [u, ht]
      rw [ciSup_neg hu0, ciSup_neg ht]
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let ρ : ℕ → ℝ := fun n ↦ min (r.toReal / 2) ((((ε : ℝ) / 2 ^ (n + 1)) ^ d⁻¹) / 2)
    have hρ_pos : ∀ n, 0 < ρ n := fun n ↦
      lt_min (div_pos hr_real two_pos)
        (div_pos (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _) two_pos)
    let u : ℕ → Set X := fun n ↦
      if ht : (t n).Nonempty then
        if ediam (t n) = 0 then ball ht.some (ρ n)
        else ball ht.some ((3 / 2 : ℝ) * (ediam (t n)).toReal)
      else ∅
    have hu_cov : F ⊆ ⋃ n, u n := fun y hy ↦ by
      obtain ⟨n, hyn⟩ := mem_iUnion.mp (hcov hy)
      have ht : (t n).Nonempty := ⟨y, hyn⟩
      refine mem_iUnion.mpr ⟨n, ?_⟩
      by_cases h0 : ediam (t n) = 0
      · have hed : edist y ht.some = 0 :=
          le_antisymm (h0 ▸ edist_le_ediam_of_mem hyn ht.some_mem) zero_le
        have hdist : dist y ht.some = 0 := by simp [dist_edist, hed]
        simpa [u, ht, h0, hdist] using hρ_pos n
      · have hne_top : ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top hr_top (hdiam n)
        have hpos : 0 < (ediam (t n)).toReal := ENNReal.toReal_pos h0 hne_top
        have hdist : dist y ht.some ≤ (ediam (t n)).toReal :=
          dist_le_diam_of_mem' hne_top hyn ht.some_mem
        have hlt : dist y ht.some < (3 / 2 : ℝ) * (ediam (t n)).toReal := by linarith
        simpa [u, ht, h0, mem_ball] using hlt
    have hu_diam : ∀ n, ediam (u n) ≤ δ := fun n ↦ by
      dsimp only [u]
      split_ifs with ht h0
      · calc
          ediam (ball ht.some (ρ n)) ≤ 2 * ENNReal.ofReal (ρ n) :=
            ediam_ball_le_two_mul_ofReal _ _
          _ ≤ 2 * ENNReal.ofReal (r.toReal / 2) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (min_le_left _ _)) zero_le
          _ = r := by
            rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
              mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal hr_top]
          _ ≤ 3 * r := le_mul_of_one_le_left zero_le (by norm_num)
          _ ≤ δ := h3r
      · have hne_top : ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top hr_top (hdiam n)
        calc
          ediam (ball ht.some ((3 / 2 : ℝ) * (ediam (t n)).toReal))
            ≤ 2 * ENNReal.ofReal ((3 / 2 : ℝ) * (ediam (t n)).toReal) :=
              ediam_ball_le_two_mul_ofReal _ _
          _ = 3 * ediam (t n) := by
              rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
              have h3 : (2 : ℝ) * ((3 / 2 : ℝ) * (ediam (t n)).toReal) =
                  3 * (ediam (t n)).toReal := by ring
              rw [h3, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hne_top]
              norm_num
          _ ≤ 3 * r := mul_le_mul_of_nonneg_left (hdiam n) zero_le
          _ ≤ δ := h3r
      · simp
    have hu_ball : ∀ n, (u n).Nonempty → ∃ x : X, ∃ r' : ℝ, 0 < r' ∧ u n = ball x r' := by
      intro n hun
      dsimp only [u] at hun ⊢
      split_ifs at hun ⊢ with ht h0
      · exact ⟨ht.some, ρ n, hρ_pos n, rfl⟩
      · have hne_top : ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top hr_top (hdiam n)
        have hpos : 0 < (ediam (t n)).toReal := ENNReal.toReal_pos h0 hne_top
        exact ⟨ht.some, (3 / 2 : ℝ) * (ediam (t n)).toReal, by positivity, rfl⟩
      · exact False.elim (Set.not_nonempty_empty hun)
    have hterm : ∀ n,
        (⨆ _ : (u n).Nonempty, ediam (u n) ^ d) ≤
          (3 : ℝ≥0∞) ^ d * (⨆ _ : (t n).Nonempty, ediam (t n) ^ d) +
            (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := fun n ↦ by
      by_cases ht : (t n).Nonempty
      · by_cases h0 : ediam (t n) = 0
        · have hle_ε : ediam (ball ht.some (ρ n)) ^ d ≤
              (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
            have h2ρ : 2 * ρ n ≤ ((ε : ℝ) / 2 ^ (n + 1)) ^ d⁻¹ := by
              calc
                2 * ρ n ≤ 2 * ((((ε : ℝ) / 2 ^ (n + 1)) ^ d⁻¹) / 2) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
                _ = ((ε : ℝ) / 2 ^ (n + 1)) ^ d⁻¹ := by ring
            have hof : ENNReal.ofReal ((ε : ℝ) / 2 ^ (n + 1)) =
                (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
              rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
                ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
                ENNReal.ofReal_ofNat, ← ENNReal.inv_pow]
            calc
              ediam (ball ht.some (ρ n)) ^ d
                ≤ (2 * ENNReal.ofReal (ρ n)) ^ d :=
                  ENNReal.rpow_le_rpow (ediam_ball_le_two_mul_ofReal _ _) hd
              _ = ENNReal.ofReal (2 * ρ n) ^ d := by
                  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
              _ ≤ ENNReal.ofReal (((ε : ℝ) / 2 ^ (n + 1)) ^ d⁻¹) ^ d :=
                  ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h2ρ) hd
              _ = ENNReal.ofReal ((((ε : ℝ) / 2 ^ (n + 1)) ^ d⁻¹) ^ d) :=
                  ENNReal.ofReal_rpow_of_nonneg (by positivity) hd
              _ = ENNReal.ofReal ((ε : ℝ) / 2 ^ (n + 1)) := by
                  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
              _ = (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := hof
          simp only [u, ht, h0, ↓reduceDIte]
          exact (iSup_le fun _ ↦ hle_ε).trans le_add_self
        · have hne_top : ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top hr_top (hdiam n)
          have hpos : 0 < (ediam (t n)).toReal := ENNReal.toReal_pos h0 hne_top
          have hle_3 : ediam (ball ht.some ((3 / 2 : ℝ) * (ediam (t n)).toReal)) ^ d ≤
              (3 : ℝ≥0∞) ^ d * ediam (t n) ^ d := by
            have hd3 : ediam (ball ht.some ((3 / 2 : ℝ) * (ediam (t n)).toReal)) ≤
                3 * ediam (t n) := by
              calc
                ediam (ball ht.some ((3 / 2 : ℝ) * (ediam (t n)).toReal))
                  ≤ 2 * ENNReal.ofReal ((3 / 2 : ℝ) * (ediam (t n)).toReal) :=
                    ediam_ball_le_two_mul_ofReal _ _
                _ = 3 * ediam (t n) := by
                    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
                    have h3 : (2 : ℝ) * ((3 / 2 : ℝ) * (ediam (t n)).toReal) =
                        3 * (ediam (t n)).toReal := by ring
                    rw [h3, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hne_top]
                    norm_num
            calc
              ediam (ball ht.some ((3 / 2 : ℝ) * (ediam (t n)).toReal)) ^ d
                ≤ (3 * ediam (t n)) ^ d := ENNReal.rpow_le_rpow hd3 hd
              _ = (3 : ℝ≥0∞) ^ d * ediam (t n) ^ d :=
                  ENNReal.mul_rpow_of_nonneg _ _ hd
          have hu_eq : u n = ball ht.some ((3 / 2 : ℝ) * (ediam (t n)).toReal) := by
            simp only [u, ht, h0, ↓reduceDIte, ↓reduceIte]
          have hun : (u n).Nonempty := by
            rw [hu_eq]
            exact ⟨ht.some, mem_ball_self (by positivity)⟩
          rw [ciSup_pos hun, hu_eq, ciSup_pos ht]
          exact hle_3.trans le_self_add
      · have hu0 : ¬(u n).Nonempty := by simp [u, ht]
        rw [ciSup_neg hu0, ciSup_neg ht]
        simp
    calc
      hausdorffBallPreMeasure δ d F
        ≤ ∑' n, ⨆ _ : (u n).Nonempty, ediam (u n) ^ d :=
            hausdorffBallPreMeasure_le_of_ball_cover hu_cov hu_diam hu_ball
      _ ≤ ∑' n, ((3 : ℝ≥0∞) ^ d * (⨆ _ : (t n).Nonempty, ediam (t n) ^ d) +
            (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 1)) := tsum_le_tsum hterm
      _ = (∑' n, (3 : ℝ≥0∞) ^ d * ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) +
            ∑' n, (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := tsum_add
      _ = (3 : ℝ≥0∞) ^ d * (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) +
            (ε : ℝ≥0∞) * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ = (3 : ℝ≥0∞) ^ d * (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) + ε := by
            rw [tsum_inv_two_pow_succ, mul_one]

/-- Scale-wise comparison bounding `Metric.hausdorffBallPreMeasure δ d F` by $3^d \muH[d](F)$
whenever $\delta > 0$ and $d \ge 0$. -/
theorem hausdorffBallPreMeasure_le_mul_hausdorffMeasure [MeasurableSpace X] [BorelSpace X]
    {δ : ℝ≥0∞} (hδ : 0 < δ) {d : ℝ} (hd : 0 ≤ d) (F : Set X) :
    hausdorffBallPreMeasure δ d F ≤ (3 : ℝ≥0∞) ^ d * μH[d] F := by
  have hr_pos : 0 < min (δ / 3) 1 := lt_min (ENNReal.div_pos hδ.ne' (by simp)) zero_lt_one
  refine (hausdorffBallPreMeasure_le_mul_iInf hδ hd F).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [Measure.hausdorffMeasure_apply]
  exact le_iSup₂ (f := fun r (_ : 0 < r) ↦
    ⨅ (t : ℕ → Set X) (_ : F ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) (min (δ / 3) 1) hr_pos

/-- For every $d \ge 0$, the ball-cover Hausdorff measure is bounded above by $3^d \muH[d](F)$. -/
theorem hausdorffBallMeasure_le_mul_hausdorffMeasure [MeasurableSpace X] [BorelSpace X]
    {d : ℝ} (hd : 0 ≤ d) (F : Set X) :
    hausdorffBallMeasure d F ≤ (3 : ℝ≥0∞) ^ d * μH[d] F := by
  rw [hausdorffBallMeasure_apply]
  exact iSup₂_le fun δ hδ ↦ hausdorffBallPreMeasure_le_mul_hausdorffMeasure hδ hd F

/-- For $d \ge 0$, a subset $F \subseteq X$ is ball-cover Hausdorff null if and only if it is
$\muH[d]$-null. -/
theorem hausdorffBallMeasure_eq_zero_iff [MeasurableSpace X] [BorelSpace X]
    {d : ℝ} (hd : 0 ≤ d) (F : Set X) :
    hausdorffBallMeasure d F = 0 ↔ μH[d] F = 0 := by
  constructor
  · intro h
    rw [← nonpos_iff_eq_zero, ← h]
    exact hausdorffMeasure_le_hausdorffBallMeasure d F
  · intro h
    rw [← nonpos_iff_eq_zero]
    exact (hausdorffBallMeasure_le_mul_hausdorffMeasure hd F).trans (by simp [h])

/-- For $d \ge 0$, $\mathcal{B}^d(F) = \infty$ if and only if $\muH[d](F) = \infty$. -/
theorem hausdorffBallMeasure_eq_top_iff [MeasurableSpace X] [BorelSpace X]
    {d : ℝ} (hd : 0 ≤ d) (F : Set X) :
    hausdorffBallMeasure d F = ⊤ ↔ μH[d] F = ⊤ := by
  constructor
  · intro h
    by_contra hne
    have hfin : (3 : ℝ≥0∞) ^ d * μH[d] F ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) hne
    exact hfin ((top_unique (h ▸ hausdorffBallMeasure_le_mul_hausdorffMeasure hd F)))
  · intro h
    exact top_unique (h ▸ hausdorffMeasure_le_hausdorffBallMeasure d F)

/-- Antitonicity of `Metric.hausdorffBallMeasure` in the dimension parameter $d \ge 0$. -/
theorem hausdorffBallMeasure_anti_dim {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (h : d₁ ≤ d₂) (F : Set X) :
    hausdorffBallMeasure d₂ F ≤ hausdorffBallMeasure d₁ F := by
  borelize X
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · rcases Measure.hausdorffMeasure_zero_or_top hlt F with hz | ht
    · rw [(hausdorffBallMeasure_eq_zero_iff (hd₁.trans h) F).mpr hz]
      exact zero_le
    · rw [(hausdorffBallMeasure_eq_top_iff hd₁ F).mpr ht]
      exact le_top

/-- The Hausdorff dimension `dimH F` of any subset $F \subseteq X$ equals the infimum of all
exponents $d \in \mathbb{R}_{\ge 0}$ with $\mathcal{B}^d(F) = 0$. -/
theorem dimH_eq_iInf_hausdorffBallMeasure (F : Set X) :
    dimH F = ⨅ (d : ℝ≥0) (_ : hausdorffBallMeasure (d : ℝ) F = 0), (d : ℝ≥0∞) := by
  borelize X
  rw [dimH_eq_iInf]
  refine iInf_congr fun d ↦ ?_
  simp only [hausdorffBallMeasure_eq_zero_iff d.coe_nonneg]

end Equivalence

/-! ### Positive-Diameter Open Balls in Normed Spaces -/

section PositiveDiameter

/-- In any nontrivial real normed space, the extended diameter of an open ball `Metric.ball x r`
($r \ge 0$) equals `ENNReal.ofReal (2 * r)`. -/
theorem ediam_ball_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (x : E) {r : ℝ} (hr : 0 ≤ r) :
    ediam (ball x r) = ENNReal.ofReal (2 * r) := by
  rw [← diam_ball_eq x hr, diam, ENNReal.ofReal_toReal isBounded_ball.ediam_ne_top]

/-- In any nontrivial real normed space, every open ball of positive radius has strictly positive
extended diameter. -/
theorem ediam_ball_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (x : E) {r : ℝ} (hr : 0 < r) :
    0 < ediam (ball x r) := by
  rw [ediam_ball_eq x hr.le, ENNReal.ofReal_pos]
  positivity

/-- In any nontrivial real normed space, every open ball of positive radius has strictly positive
diameter. -/
theorem diam_ball_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (x : E) {r : ℝ} (hr : 0 < r) :
    0 < diam (ball x r) := by
  rw [diam_ball_eq x hr.le]
  positivity

/-- Whenever every positive-radius open ball in $X$ has strictly positive extended diameter,
`Metric.hausdorffBallPreMeasure` agrees with the infimum restricted to covers whose nonempty balls
satisfy $0 < \mathrm{ediam}(B_n) \le \delta$. -/
theorem hausdorffBallPreMeasure_eq_iInf_ediam_pos_of_forall {X : Type*} [PseudoMetricSpace X]
    (hpos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < ediam (ball x r))
    (δ : ℝ≥0∞) (d : ℝ) (F : Set X) :
    hausdorffBallPreMeasure δ d F =
      ⨅ (t : ℕ → Set X) (_ : F ⊆ ⋃ n, t n)
        (_ : ∀ n, (t n).Nonempty → 0 < ediam (t n) ∧ ediam (t n) ≤ δ)
        (_ : ∀ n, (t n).Nonempty → ∃ x : X, ∃ r : ℝ, 0 < r ∧ t n = ball x r),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d := by
  rw [hausdorffBallPreMeasure_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun t hcov ↦ le_iInf₂ fun hdiam hball ↦ ?_
    refine iInf₂_le_of_le t hcov (iInf₂_le_of_le (fun n ↦ ?_) hball le_rfl)
    by_cases htn : (t n).Nonempty
    · exact (hdiam n htn).2
    · rw [not_nonempty_iff_eq_empty.mp htn, ediam_empty]
      exact (zero_le : (0 : ℝ≥0∞) ≤ δ)
  · refine le_iInf₂ fun t hcov ↦ le_iInf₂ fun hdiam hball ↦ ?_
    refine iInf₂_le_of_le t hcov (iInf₂_le_of_le (fun n htn ↦ ?_) hball le_rfl)
    obtain ⟨x, r, hr, htr⟩ := hball n htn
    exact ⟨htr ▸ hpos x hr, hdiam n⟩

/-- In any nontrivial real normed space, `Metric.hausdorffBallPreMeasure` agrees with the infimum
restricted to covers whose nonempty open balls satisfy $0 < \mathrm{ediam}(B_n) \le \delta$. -/
theorem hausdorffBallPreMeasure_eq_iInf_ediam_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (δ : ℝ≥0∞) (d : ℝ) (F : Set E) :
    hausdorffBallPreMeasure δ d F =
      ⨅ (t : ℕ → Set E) (_ : F ⊆ ⋃ n, t n)
        (_ : ∀ n, (t n).Nonempty → 0 < ediam (t n) ∧ ediam (t n) ≤ δ)
        (_ : ∀ n, (t n).Nonempty → ∃ x : E, ∃ r : ℝ, 0 < r ∧ t n = ball x r),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d :=
  hausdorffBallPreMeasure_eq_iInf_ediam_pos_of_forall ediam_ball_pos δ d F

end PositiveDiameter

/-! ### Exact Evaluations on $[0, 1] \subseteq \mathbb{R}$ -/

section Evaluations

/-- Exact $1$-dimensional ball-cover Hausdorff measure of $[0, 1] \subseteq \mathbb{R}$:
$\mathcal{B}^1([0, 1]) = 1$. -/
theorem hausdorffBallMeasure_one_Icc_zero_one :
    hausdorffBallMeasure 1 (Icc (0 : ℝ) 1) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [hausdorffBallMeasure_apply]
    refine iSup₂_le fun δ hδ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ' : ℝ≥0∞ := min δ 1
    have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
    have hδ'_top : δ' ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
    have hδ'_real : 0 < δ'.toReal := ENNReal.toReal_pos hδ'_pos.ne' hδ'_top
    obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt (half_pos hδ'_real)
    let M : ℕ := N + 1
    have hM_pos : (0 : ℝ) < M := by positivity
    have hM_lt : (1 : ℝ) / M < δ'.toReal / 2 := by simpa [M] using hN_lt
    let gap : ℝ := δ'.toReal / 2 - 1 / M
    have hgap_pos : 0 < gap := sub_pos.mpr hM_lt
    let η : ℝ := min (gap / 2) ((ε : ℝ) / (2 * M))
    have hη_pos : 0 < η := lt_min (half_pos hgap_pos) (div_pos hε (by positivity))
    let x : Fin M → ℝ := fun k ↦ ((k : ℝ) + 1 / 2) / M
    let r : ℝ := 1 / (2 * M) + η
    have hr_pos : 0 < r := by positivity
    have hr_diam : ∀ k : Fin M, ediam (ball (x k) r) ≤ δ := fun k ↦ by
      have h2r : 2 * r ≤ δ'.toReal := by
        have hη_gap : 2 * η ≤ gap := by
          calc
            2 * η ≤ 2 * (gap / 2) := mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two
            _ = gap := by ring
        calc
          2 * r = 1 / M + 2 * η := by dsimp only [r]; ring
          _ ≤ 1 / M + gap := by linarith
          _ = δ'.toReal / 2 := by dsimp only [gap]; ring
          _ ≤ δ'.toReal := half_le_self hδ'_real.le
      calc
        ediam (ball (x k) r) = ENNReal.ofReal (2 * r) := ediam_ball_eq _ hr_pos.le
        _ ≤ ENNReal.ofReal δ'.toReal := ENNReal.ofReal_le_ofReal h2r
        _ = δ' := ENNReal.ofReal_toReal hδ'_top
        _ ≤ δ := min_le_left _ _
    have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ k ∈ (Finset.univ : Finset (Fin M)), ball (x k) r := by
      intro y ⟨hy0, hy1⟩
      rcases eq_or_lt_of_le hy1 with rfl | hy_lt
      · refine mem_biUnion (Finset.mem_univ ⟨N, Nat.lt_succ_self N⟩) ?_
        rw [mem_ball, Real.dist_eq]
        have hval : 1 - x ⟨N, Nat.lt_succ_self N⟩ = 1 / (2 * (M : ℝ)) := by
          dsimp only [x, M]
          push_cast
          field_simp
          ring
        rw [hval, abs_of_pos (by positivity)]
        linarith
      · let k : ℕ := ⌊y * M⌋₊
        have hk_lt : k < M := Nat.floor_lt (by positivity) |>.mpr (by nlinarith)
        have hk_lo : (k : ℝ) ≤ y * M := Nat.floor_le (by positivity)
        have hk_hi : y * M < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        refine mem_biUnion (Finset.mem_univ ⟨k, hk_lt⟩) ?_
        rw [mem_ball, Real.dist_eq]
        have hk_lo_div : (k : ℝ) / M ≤ y := (div_le_iff₀ hM_pos).mpr hk_lo
        have hk_hi_div : y < ((k : ℝ) + 1) / M := (lt_div_iff₀ hM_pos).mpr hk_hi
        have hdiv1 : ((k : ℝ) + 1 / 2) / M - 1 / (2 * (M : ℝ)) = (k : ℝ) / M := by
          field_simp; ring
        have hdiv2 : ((k : ℝ) + 1 / 2) / M + 1 / (2 * (M : ℝ)) = ((k : ℝ) + 1) / M := by
          field_simp; ring
        have habs : |y - x ⟨k, hk_lt⟩| ≤ 1 / (2 * (M : ℝ)) := by
          dsimp only [x]
          rw [abs_le]
          constructor <;> linarith
        exact habs.trans_lt (by linarith)
    have hsum := hausdorffBallPreMeasure_le_sum_ball (Finset.univ : Finset (Fin M))
      (d := 1) (x := x) (r := fun _ ↦ r) (fun _ _ ↦ hr_pos) (fun k _ ↦ hr_diam k) hcov
    have hM2r : (M : ℝ) * (2 * r) ≤ 1 + ε := by
      have hη_eps : η ≤ (ε : ℝ) / (2 * M) := min_le_right _ _
      have hmul : (M : ℝ) * (2 * η) ≤ ε := by
        calc
          (M : ℝ) * (2 * η) ≤ (M : ℝ) * (2 * ((ε : ℝ) / (2 * M))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_eps zero_le_two) hM_pos.le
          _ = ε := by field_simp
      calc
        (M : ℝ) * (2 * r) = (M : ℝ) * (1 / M) + (M : ℝ) * (2 * η) := by
          dsimp only [r]; ring
        _ = 1 + (M : ℝ) * (2 * η) := by rw [mul_one_div_cancel hM_pos.ne']
        _ ≤ 1 + ε := by linarith
    calc
      hausdorffBallPreMeasure δ 1 (Icc (0 : ℝ) 1)
        ≤ ∑ k ∈ (Finset.univ : Finset (Fin M)), ediam (ball (x k) r) ^ (1 : ℝ) := hsum
      _ = ENNReal.ofReal ((M : ℝ) * (2 * r)) := by
          simp_rw [ENNReal.rpow_one, ediam_ball_eq _ hr_pos.le]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
      _ ≤ ENNReal.ofReal (1 + ε) := ENNReal.ofReal_le_ofReal hM2r
      _ = 1 + ε := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
            ENNReal.ofReal_coe_nnreal]
  · calc
      (1 : ℝ≥0∞) = volume (Icc (0 : ℝ) 1) := by simp
      _ = μH[1] (Icc (0 : ℝ) 1) := by rw [hausdorffMeasure_real]
      _ ≤ hausdorffBallMeasure 1 (Icc (0 : ℝ) 1) := hausdorffMeasure_le_hausdorffBallMeasure 1 _

/-- The $1$-dimensional ball-cover Hausdorff measure of $[0, 1] \subseteq \mathbb{R}$ is
strictly positive and finite. -/
theorem hausdorffBallMeasure_Icc_zero_one :
    0 < hausdorffBallMeasure 1 (Icc (0 : ℝ) 1) ∧
      hausdorffBallMeasure 1 (Icc (0 : ℝ) 1) < ⊤ := by
  rw [hausdorffBallMeasure_one_Icc_zero_one]
  exact ⟨zero_lt_one, ENNReal.one_lt_top⟩

private lemma dimH_Icc_zero_one : dimH (Icc (0 : ℝ) 1) = 1 := by
  have hne : (interior (Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]
    exact ⟨1 / 2, by norm_num, by norm_num⟩
  simpa using Real.dimH_of_nonempty_interior hne

/-- For every $d > 1$, $\mathcal{B}^d([0, 1]) = 0$ on $\mathbb{R}$. -/
theorem hausdorffBallMeasure_Icc_zero_one_of_one_lt {d : ℝ} (hd : 1 < d) :
    hausdorffBallMeasure d (Icc (0 : ℝ) 1) = 0 := by
  lift d to ℝ≥0 using (zero_le_one.trans hd.le)
  rw [hausdorffBallMeasure_eq_zero_iff d.coe_nonneg]
  refine hausdorffMeasure_of_dimH_lt ?_
  rw [dimH_Icc_zero_one, ENNReal.one_lt_coe_iff]
  exact_mod_cast hd

/-- For every $0 \le d < 1$, $\mathcal{B}^d([0, 1]) = \infty$ on $\mathbb{R}$. -/
theorem hausdorffBallMeasure_Icc_zero_one_of_lt_one {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    hausdorffBallMeasure d (Icc (0 : ℝ) 1) = ⊤ := by
  lift d to ℝ≥0 using hd0
  rw [hausdorffBallMeasure_eq_top_iff d.coe_nonneg]
  refine hausdorffMeasure_of_lt_dimH ?_
  rw [dimH_Icc_zero_one, ENNReal.coe_lt_one_iff]
  exact_mod_cast hd1

end Evaluations

end Metric
