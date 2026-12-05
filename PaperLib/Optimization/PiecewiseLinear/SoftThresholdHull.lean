module

public import PaperLib.Optimization.PiecewiseLinear.BoxActivation

import Mathlib.Tactic.Linarith

/-!
# Exact Polyhedral Convex Hull of Soft-Thresholding on a Box

Exact halfspace characterization, single-branch reductions, sign-splitting separation,
sorted-prefix separation equivalence, mixed-integer big-M exactness, and sharpness witnesses for
the graph of `y ↦ softThreshold lam (dotProduct a y)` over an axis-aligned box `box lb ub`.

## Main declarations

- **Envelope predicates, duality, and convexity**: `Optimization.IsSoftThreshUpperEnvelope`,
  `Optimization.isSoftThreshUpperEnvelope_def`, `Optimization.isSoftThreshUpperEnvelope_iff`,
  `Optimization.IsSoftThreshUpperEnvelope.mono_le`, `Optimization.IsSoftThreshLowerEnvelope`,
  `Optimization.isSoftThreshLowerEnvelope_def`, `Optimization.isSoftThreshLowerEnvelope_iff`,
  `Optimization.IsSoftThreshLowerEnvelope.mono_ge`, `Optimization.IsSoftThreshHullPolytope`,
  `Optimization.isSoftThreshHullPolytope_def`, `Optimization.isSoftThreshHullPolytope_iff`,
  `Optimization.isSoftThreshHullPolytope_neg_iff`, `Optimization.convex_isSoftThreshUpperEnvelope`,
  `Optimization.convex_isSoftThreshLowerEnvelope`, `Optimization.convex_isSoftThreshHullPolytope`.
- **Soundness, completeness, and exact convex hull**:
  `Optimization.isSoftThreshUpperEnvelope_softThreshold`,
  `Optimization.isSoftThreshLowerEnvelope_softThreshold`,
  `Optimization.isSoftThreshHullPolytope_softThreshold`,
  `Optimization.graphOnBox_softThreshold_subset_isSoftThreshHullPolytope`,
  `Optimization.convexHull_graphOnBox_softThreshold_subset`,
  `Optimization.isSoftThreshHullPolytope_subset_convexHull_graphOnBox_softThreshold`,
  `Optimization.mem_convexHull_graphOnBox_softThreshold_iff`.
- **Branch simplifications, sign-splitting, and sorted-prefix separation**:
  `Optimization.isSoftThreshHullPolytope_iff_of_le_boxMin`,
  `Optimization.mem_convexHull_graphOnBox_softThreshold_iff_of_le_boxMin`,
  `Optimization.isSoftThreshHullPolytope_iff_of_boxMax_le_neg`,
  `Optimization.mem_convexHull_graphOnBox_softThreshold_iff_of_boxMax_le_neg`,
  `Optimization.isSoftThreshHullPolytope_iff_of_neg_le_boxMin_of_boxMax_le`,
  `Optimization.mem_convexHull_graphOnBox_softThreshold_iff_of_neg_le_boxMin_of_boxMax_le`,
  `Optimization.isSoftThreshUpperEnvelope_of_nonpos_of_le_add`,
  `Optimization.isSoftThreshLowerEnvelope_of_nonneg_of_sub_le`,
  `Optimization.isSoftThreshHullPolytope_iff_sign_split`,
  `Optimization.isSoftThreshUpperEnvelope_iff_prefix`,
  `Optimization.isSoftThreshLowerEnvelope_iff_suffix`.
- **Big-M mixed-integer formulation and sharpness witnesses**:
  `Optimization.IsSoftThreshBigM`, `Optimization.isSoftThreshBigM_def`,
  `Optimization.isSoftThreshBigM_iff`, `Optimization.exists_isSoftThreshBigM_iff`,
  `Optimization.exists_isSoftThreshBigM_box_iff`,
  `Optimization.softThresholdHull_fin2_tight_witness`,
  `Optimization.softThresholdHull_fin2_secant_sharpness_witness`.
-/

@[expose] public section

namespace Optimization

/-! ### Private algebraic helpers for secant and crossing bounds -/

section PrivateActSum

variable {ι : Type*}

private noncomputable def softActSum (a lb ub y : ι → ℝ) (I : Finset ι) : ℝ :=
  ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i)

private lemma softActSum_nonneg (a : ι → ℝ) {lb ub y : ι → ℝ} (hy : y ∈ box lb ub)
    (I : Finset ι) : 0 ≤ softActSum a lb ub y I :=
  Finset.sum_nonneg fun i _ ↦ mul_sub_lowerCorner_nonneg a hy i

end PrivateActSum

section PrivateSubsetHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def softComplRes (a lb ub y : ι → ℝ) (I : Finset ι) : ℝ :=
  ∑ j ∈ Iᶜ, a j * (y j - upperCorner a lb ub j) + subsetLowerBound a lb ub I

private noncomputable def softRatio (a lb ub : ι → ℝ) (lam : ℝ) (y : ι → ℝ) (I : Finset ι) : ℝ :=
  (softComplRes a lb ub y I + lam) / (subsetLowerBound a lb ub I + lam)

private noncomputable def softSecant (a lb ub : ι → ℝ) (lam : ℝ) (y : ι → ℝ) (I : Finset ι) : ℝ :=
  softActSum a lb ub y I +
    ((subsetLowerBound a lb ub I - lam) / (subsetLowerBound a lb ub I + lam)) *
      (softComplRes a lb ub y I + lam)

private noncomputable def softCross (a lb ub : ι → ℝ) (lam : ℝ) (y : ι → ℝ)
    (I : Finset ι) (o : ι) : ℝ :=
  softActSum a lb ub y I +
    ((subsetLowerBound a lb ub I - lam) / (upperCorner a lb ub o - lowerCorner a lb ub o)) *
      (y o - lowerCorner a lb ub o)

private lemma softActSum_add_softComplRes (a lb ub y : ι → ℝ) (I : Finset ι) :
    softActSum a lb ub y I + softComplRes a lb ub y I = dotProduct a y := by
  simp only [softActSum, softComplRes]; linarith [dotProduct_eq_subsetLowerBound_add a lb ub y I]

private lemma softComplRes_le_subsetLowerBound (a : ι → ℝ) {lb ub y : ι → ℝ} (hy : y ∈ box lb ub)
    (I : Finset ι) : softComplRes a lb ub y I ≤ subsetLowerBound a lb ub I := by
  simp only [softComplRes]
  linarith [Finset.sum_nonpos (s := Iᶜ) fun j _ ↦ mul_sub_upperCorner_nonpos a hy j]

private lemma softSecant_sub_dotProduct_add (a lb ub : ι → ℝ) {lam : ℝ} (y : ι → ℝ) {I : Finset ι}
    (hpos : 0 < subsetLowerBound a lb ub I + lam) :
    softSecant a lb ub lam y I - (dotProduct a y + lam) =
      -2 * lam * softRatio a lb ub lam y I := by
  rw [← softActSum_add_softComplRes a lb ub y I]
  simp only [softSecant, softRatio]; have hne := hpos.ne'; field_simp [hne]; ring

private lemma softSecant_sub_dotProduct_sub (a lb ub : ι → ℝ) {lam : ℝ} (y : ι → ℝ) {I : Finset ι}
    (hpos : 0 < subsetLowerBound a lb ub I + lam) :
    softSecant a lb ub lam y I - (dotProduct a y - lam) =
      (2 * lam / (subsetLowerBound a lb ub I + lam)) *
        (subsetLowerBound a lb ub I - softComplRes a lb ub y I) := by
  rw [← softActSum_add_softComplRes a lb ub y I]
  simp only [softSecant]; have hne := hpos.ne'; field_simp [hne]; ring

private lemma max_zero_add_le_softSecant {a lb ub y : ι → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hy : y ∈ box lb ub) {I : Finset ι} (hI : lam ≤ subsetLowerBound a lb ub I) :
    0 ≤ softSecant a lb ub lam y I ∨ dotProduct a y + lam ≤ softSecant a lb ub lam y I := by
  have hAct : 0 ≤ softActSum a lb ub y I := softActSum_nonneg a hy I
  rcases eq_or_lt_of_le (add_nonneg (hlam.trans hI) hlam) with hzero | hpos
  · left; simp only [softSecant, ← hzero, div_zero, zero_mul, add_zero]; exact hAct
  · by_cases hB_pos : 0 ≤ softComplRes a lb ub y I + lam
    · left; simp only [softSecant]
      exact add_nonneg hAct (mul_nonneg (div_nonneg (by linarith) hpos.le) hB_pos)
    · right
      have hdiff := softSecant_sub_dotProduct_add a lb ub y hpos
      have hrat_nonpos : softRatio a lb ub lam y I ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
      nlinarith

private lemma softSecant_neg_eq (a lb ub : ι → ℝ) (lam : ℝ) (y : ι → ℝ) (I : Finset ι) :
    ∑ i ∈ I, (-a) i * (y i - lowerCorner (-a) lb ub i) +
        ((subsetLowerBound (-a) lb ub I - lam) / (subsetLowerBound (-a) lb ub I + lam)) *
          (∑ j ∈ Iᶜ, (-a) j * (y j - upperCorner (-a) lb ub j) +
            subsetLowerBound (-a) lb ub I + lam) =
      -(∑ i ∈ I, a i * (y i - upperCorner a lb ub i) +
        ((subsetUpperBound a lb ub I + lam) / (subsetUpperBound a lb ub I - lam)) *
          (∑ j ∈ Iᶜ, a j * (y j - lowerCorner a lb ub j) + subsetUpperBound a lb ub I - lam)) := by
  rw [subsetLowerBound_neg_eq_neg_subsetUpperBound]
  simp_rw [neg_mul_sub_lowerCorner_neg, neg_mul_sub_upperCorner_neg, Finset.sum_neg_distrib]
  rw [show (-subsetUpperBound a lb ub I - lam) / (-subsetUpperBound a lb ub I + lam) =
      (subsetUpperBound a lb ub I + lam) / (subsetUpperBound a lb ub I - lam) by
    rw [show -subsetUpperBound a lb ub I - lam = -(subsetUpperBound a lb ub I + lam) by ring,
      show -subsetUpperBound a lb ub I + lam = -(subsetUpperBound a lb ub I - lam) by ring,
      neg_div_neg_eq]]
  ring

private lemma softCross_neg_eq {a lb ub : ι → ℝ} (lam : ℝ) (y : ι → ℝ) (I : Finset ι) {o : ι}
    (hao : a o ≠ 0) :
    ∑ i ∈ I, (-a) i * (y i - lowerCorner (-a) lb ub i) +
        ((subsetLowerBound (-a) lb ub I - lam) /
          (upperCorner (-a) lb ub o - lowerCorner (-a) lb ub o)) *
          (y o - lowerCorner (-a) lb ub o) =
      -(∑ i ∈ I, a i * (y i - upperCorner a lb ub i) +
        ((subsetUpperBound a lb ub I + lam) / (lowerCorner a lb ub o - upperCorner a lb ub o)) *
          (y o - upperCorner a lb ub o)) := by
  rw [subsetLowerBound_neg_eq_neg_subsetUpperBound, upperCorner_neg_of_ne_zero lb ub hao,
    lowerCorner_neg_of_ne_zero lb ub hao]
  simp_rw [neg_mul_sub_lowerCorner_neg, Finset.sum_neg_distrib]
  rw [show -subsetUpperBound a lb ub I - lam = -(subsetUpperBound a lb ub I + lam) by ring,
    neg_div, neg_mul]
  ring

end PrivateSubsetHelpers

/-! ### Upper and lower envelope predicates, sign duality, and convexity -/

section EnvelopesAndPolytope

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Polyhedral upper-envelope inequalities for `softThreshold lam (dotProduct a y)` on
`box lb ub`. -/
def IsSoftThreshUpperEnvelope (a lb ub : ι → ℝ) (lam : ℝ) (y : ι → ℝ) (w : ℝ) : Prop :=
  w ≤ dotProduct a y + lam ∧
  (boxMax a lb ub ≤ lam → w ≤ 0) ∧
  (∀ I : Finset ι, lam ≤ subsetLowerBound a lb ub I →
    w ≤ ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
      ((subsetLowerBound a lb ub I - lam) / (subsetLowerBound a lb ub I + lam)) *
        (∑ j ∈ Iᶜ, a j * (y j - upperCorner a lb ub j) + subsetLowerBound a lb ub I + lam)) ∧
  (∀ I : Finset ι, ∀ o : ι, o ∉ I → lam ≤ subsetLowerBound a lb ub I →
    subsetLowerBound a lb ub (insert o I) < lam →
    w ≤ ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
      ((subsetLowerBound a lb ub I - lam) / (upperCorner a lb ub o - lowerCorner a lb ub o)) *
        (y o - lowerCorner a lb ub o))

/-- Definitional equality for `IsSoftThreshUpperEnvelope`. -/
theorem isSoftThreshUpperEnvelope_def (a lb ub : ι → ℝ) (lam : ℝ) (y : ι → ℝ) (w : ℝ) :
    IsSoftThreshUpperEnvelope a lb ub lam y w =
      (w ≤ dotProduct a y + lam ∧
      (boxMax a lb ub ≤ lam → w ≤ 0) ∧
      (∀ I : Finset ι, lam ≤ subsetLowerBound a lb ub I →
        w ≤ ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
          ((subsetLowerBound a lb ub I - lam) / (subsetLowerBound a lb ub I + lam)) *
            (∑ j ∈ Iᶜ, a j * (y j - upperCorner a lb ub j) + subsetLowerBound a lb ub I + lam)) ∧
      (∀ I : Finset ι, ∀ o : ι, o ∉ I → lam ≤ subsetLowerBound a lb ub I →
        subsetLowerBound a lb ub (insert o I) < lam →
        w ≤ ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
          ((subsetLowerBound a lb ub I - lam) / (upperCorner a lb ub o - lowerCorner a lb ub o)) *
            (y o - lowerCorner a lb ub o))) := rfl

/-- Logical equivalence unfolding `IsSoftThreshUpperEnvelope`. -/
theorem isSoftThreshUpperEnvelope_iff {a lb ub : ι → ℝ} {lam : ℝ} {y : ι → ℝ} {w : ℝ} :
    IsSoftThreshUpperEnvelope a lb ub lam y w ↔
      w ≤ dotProduct a y + lam ∧
      (boxMax a lb ub ≤ lam → w ≤ 0) ∧
      (∀ I : Finset ι, lam ≤ subsetLowerBound a lb ub I →
        w ≤ ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
          ((subsetLowerBound a lb ub I - lam) / (subsetLowerBound a lb ub I + lam)) *
            (∑ j ∈ Iᶜ, a j * (y j - upperCorner a lb ub j) + subsetLowerBound a lb ub I + lam)) ∧
      (∀ I : Finset ι, ∀ o : ι, o ∉ I → lam ≤ subsetLowerBound a lb ub I →
        subsetLowerBound a lb ub (insert o I) < lam →
        w ≤ ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
          ((subsetLowerBound a lb ub I - lam) / (upperCorner a lb ub o - lowerCorner a lb ub o)) *
            (y o - lowerCorner a lb ub o)) := Iff.rfl

/-- Downward monotonicity of `IsSoftThreshUpperEnvelope` in the height `w`. -/
theorem IsSoftThreshUpperEnvelope.mono_le {a lb ub : ι → ℝ} {lam : ℝ} {y : ι → ℝ} {w₁ w₂ : ℝ}
    (hle : w₁ ≤ w₂) (h : IsSoftThreshUpperEnvelope a lb ub lam y w₂) :
    IsSoftThreshUpperEnvelope a lb ub lam y w₁ :=
  ⟨hle.trans h.1, fun hm ↦ hle.trans (h.2.1 hm), fun I hI ↦ hle.trans (h.2.2.1 I hI),
    fun I o ho hI hIo ↦ hle.trans (h.2.2.2 I o ho hI hIo)⟩

/-- Polyhedral lower-envelope inequalities for `softThreshold lam (dotProduct a y)` on
`box lb ub`, defined by odd reflection `(-a, -w)` of `IsSoftThreshUpperEnvelope`. -/
def IsSoftThreshLowerEnvelope (a lb ub : ι → ℝ) (lam : ℝ) (y : ι → ℝ) (w : ℝ) : Prop :=
  IsSoftThreshUpperEnvelope (-a) lb ub lam y (-w)

/-- Definitional equality for `IsSoftThreshLowerEnvelope`. -/
theorem isSoftThreshLowerEnvelope_def (a lb ub : ι → ℝ) (lam : ℝ) (y : ι → ℝ) (w : ℝ) :
    IsSoftThreshLowerEnvelope a lb ub lam y w =
      IsSoftThreshUpperEnvelope (-a) lb ub lam y (-w) := rfl

/-- Explicit characterization of `IsSoftThreshLowerEnvelope` in terms of `subsetUpperBound`,
`upperCorner`, `lowerCorner`, and `boxMin`. -/
theorem isSoftThreshLowerEnvelope_iff {a lb ub : ι → ℝ} {lam : ℝ} {y : ι → ℝ} {w : ℝ} :
    IsSoftThreshLowerEnvelope a lb ub lam y w ↔
      dotProduct a y - lam ≤ w ∧
      (-lam ≤ boxMin a lb ub → 0 ≤ w) ∧
      (∀ I : Finset ι, subsetUpperBound a lb ub I ≤ -lam →
        ∑ i ∈ I, a i * (y i - upperCorner a lb ub i) +
          ((subsetUpperBound a lb ub I + lam) / (subsetUpperBound a lb ub I - lam)) *
            (∑ j ∈ Iᶜ, a j * (y j - lowerCorner a lb ub j) + subsetUpperBound a lb ub I - lam) ≤
          w) ∧
      (∀ I : Finset ι, ∀ o : ι, o ∉ I → subsetUpperBound a lb ub I ≤ -lam →
        -lam < subsetUpperBound a lb ub (insert o I) →
        ∑ i ∈ I, a i * (y i - upperCorner a lb ub i) +
          ((subsetUpperBound a lb ub I + lam) / (lowerCorner a lb ub o - upperCorner a lb ub o)) *
            (y o - upperCorner a lb ub o) ≤ w) := by
  rw [isSoftThreshLowerEnvelope_def, isSoftThreshUpperEnvelope_iff, neg_dotProduct, boxMax_neg]
  refine and_congr ?_ (and_congr ?_ (and_congr (forall_congr' fun I ↦ ?_)
    (forall_congr' fun I ↦ forall_congr' fun o ↦ imp_congr_right fun _ ↦ ?_)))
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h hm <;> linarith [h (by linarith)]
  · rw [softSecant_neg_eq, subsetLowerBound_neg_eq_neg_subsetUpperBound]
    exact ⟨fun h hI ↦ by linarith [h (by linarith)], fun h hI ↦ by linarith [h (by linarith)]⟩
  · constructor <;> intro h hI hIo
    · obtain ⟨_, hao, _, _⟩ := nondegenerate_of_subsetUpperBound_lt_insert (hI.trans_lt hIo)
      have hh := h (by rw [subsetLowerBound_neg_eq_neg_subsetUpperBound]; linarith)
        (by rw [subsetLowerBound_neg_eq_neg_subsetUpperBound]; linarith)
      rw [softCross_neg_eq lam y I hao] at hh; linarith
    · rw [subsetLowerBound_neg_eq_neg_subsetUpperBound] at hI
      rw [subsetLowerBound_neg_eq_neg_subsetUpperBound] at hIo
      obtain ⟨_, hao, _, _⟩ := nondegenerate_of_subsetUpperBound_lt_insert
        (show subsetUpperBound a lb ub I < subsetUpperBound a lb ub (insert o I) by linarith)
      rw [softCross_neg_eq lam y I hao]; linarith [h (by linarith) (by linarith)]

/-- Upward monotonicity of `IsSoftThreshLowerEnvelope` in the height `w`. -/
theorem IsSoftThreshLowerEnvelope.mono_ge {a lb ub : ι → ℝ} {lam : ℝ} {y : ι → ℝ} {w₁ w₂ : ℝ}
    (hle : w₁ ≤ w₂) (h : IsSoftThreshLowerEnvelope a lb ub lam y w₁) :
    IsSoftThreshLowerEnvelope a lb ub lam y w₂ :=
  IsSoftThreshUpperEnvelope.mono_le (neg_le_neg hle) h

/-- Full polyhedral convex-hull relaxation of `w = softThreshold lam (dotProduct a y)` over
`box lb ub`. -/
def IsSoftThreshHullPolytope (a lb ub : ι → ℝ) (lam : ℝ) (y : ι → ℝ) (w : ℝ) : Prop :=
  y ∈ box lb ub ∧ IsSoftThreshUpperEnvelope a lb ub lam y w ∧
    IsSoftThreshLowerEnvelope a lb ub lam y w

/-- Definitional equality for `IsSoftThreshHullPolytope`. -/
theorem isSoftThreshHullPolytope_def (a lb ub : ι → ℝ) (lam : ℝ) (y : ι → ℝ) (w : ℝ) :
    IsSoftThreshHullPolytope a lb ub lam y w =
      (y ∈ box lb ub ∧ IsSoftThreshUpperEnvelope a lb ub lam y w ∧
        IsSoftThreshLowerEnvelope a lb ub lam y w) := rfl

/-- Logical equivalence unfolding `IsSoftThreshHullPolytope`. -/
@[simp, grind =]
theorem isSoftThreshHullPolytope_iff {a lb ub : ι → ℝ} {lam : ℝ} {y : ι → ℝ} {w : ℝ} :
    IsSoftThreshHullPolytope a lb ub lam y w ↔
      y ∈ box lb ub ∧ IsSoftThreshUpperEnvelope a lb ub lam y w ∧
        IsSoftThreshLowerEnvelope a lb ub lam y w := Iff.rfl

/-- Odd symmetry of `IsSoftThreshHullPolytope` under `(a, w) ↦ (-a, -w)`. -/
theorem isSoftThreshHullPolytope_neg_iff (a lb ub : ι → ℝ) (lam : ℝ) (y : ι → ℝ) (w : ℝ) :
    IsSoftThreshHullPolytope (-a) lb ub lam y (-w) ↔
      IsSoftThreshHullPolytope a lb ub lam y w := by
  simp only [isSoftThreshHullPolytope_iff, isSoftThreshLowerEnvelope_def, neg_neg]; tauto

/-- Convexity of the upper-envelope halfspace intersection in `(y, w)`. -/
theorem convex_isSoftThreshUpperEnvelope (a lb ub : ι → ℝ) (lam : ℝ) :
    Convex ℝ {p : (ι → ℝ) × ℝ | IsSoftThreshUpperEnvelope a lb ub lam p.1 p.2} := by
  rintro ⟨y₁, w₁⟩ h₁ ⟨y₂, w₂⟩ h₂ s t hs ht hst
  change IsSoftThreshUpperEnvelope a lb ub lam y₁ w₁ at h₁
  change IsSoftThreshUpperEnvelope a lb ub lam y₂ w₂ at h₂
  change IsSoftThreshUpperEnvelope a lb ub lam (s • y₁ + t • y₂) (s * w₁ + t * w₂)
  have hbound : ∀ {f : (ι → ℝ) → ℝ}, f (s • y₁ + t • y₂) = s * f y₁ + t * f y₂ →
      w₁ ≤ f y₁ → w₂ ≤ f y₂ → s * w₁ + t * w₂ ≤ f (s • y₁ + t • y₂) :=
    fun hf hw₁ hw₂ ↦ by rw [hf]; nlinarith
  have hsum_aff : ∀ (S : Finset ι) (c : ι → ℝ),
      ∑ i ∈ S, a i * ((s • y₁ + t • y₂) i - c i) =
        s * ∑ i ∈ S, a i * (y₁ i - c i) + t * ∑ i ∈ S, a i * (y₂ i - c i) := by
    intro S c; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a i * (s * y₁ i + t * y₂ i - c i)
        = a i * (s * y₁ i + t * y₂ i - (s + t) * c i) := by rw [hst, one_mul]
      _ = s * (a i * (y₁ i - c i)) + t * (a i * (y₂ i - c i)) := by ring
  refine ⟨?_, fun hm ↦ by nlinarith [h₁.2.1 hm, h₂.2.1 hm], ?_, ?_⟩
  · refine hbound (f := fun y ↦ dotProduct a y + lam) ?_ h₁.1 h₂.1
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc s * dotProduct a y₁ + t * dotProduct a y₂ + lam
        = s * dotProduct a y₁ + t * dotProduct a y₂ + (s + t) * lam := by rw [hst, one_mul]
      _ = s * (dotProduct a y₁ + lam) + t * (dotProduct a y₂ + lam) := by ring
  · intro I hI
    refine hbound (f := fun y ↦ softSecant a lb ub lam y I) ?_ (h₁.2.2.1 I hI) (h₂.2.2.1 I hI)
    dsimp only [softSecant, softActSum, softComplRes]
    rw [hsum_aff I (lowerCorner a lb ub), hsum_aff Iᶜ (upperCorner a lb ub)]
    set q := subsetLowerBound a lb ub I + lam
    calc _ = s * (∑ i ∈ I, a i * (y₁ i - lowerCorner a lb ub i) +
            ((subsetLowerBound a lb ub I - lam) / q) *
              (∑ j ∈ Iᶜ, a j * (y₁ j - upperCorner a lb ub j) + q)) +
          t * (∑ i ∈ I, a i * (y₂ i - lowerCorner a lb ub i) +
            ((subsetLowerBound a lb ub I - lam) / q) *
              (∑ j ∈ Iᶜ, a j * (y₂ j - upperCorner a lb ub j) + q)) +
          ((subsetLowerBound a lb ub I - lam) / q) * (1 - (s + t)) * q := by ring
      _ = _ := by rw [hst]; ring
  · intro I o ho hI hIo
    refine hbound (f := fun y ↦ softCross a lb ub lam y I o) ?_
      (h₁.2.2.2 I o ho hI hIo) (h₂.2.2.2 I o ho hI hIo)
    dsimp only [softCross, softActSum]
    rw [hsum_aff I (lowerCorner a lb ub)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set q := (subsetLowerBound a lb ub I - lam) / (upperCorner a lb ub o - lowerCorner a lb ub o)
    calc _ = s * (∑ i ∈ I, a i * (y₁ i - lowerCorner a lb ub i) +
            q * (y₁ o - lowerCorner a lb ub o)) +
          t * (∑ i ∈ I, a i * (y₂ i - lowerCorner a lb ub i) +
            q * (y₂ o - lowerCorner a lb ub o)) -
          q * (1 - (s + t)) * lowerCorner a lb ub o := by ring
      _ = _ := by rw [hst]; ring

/-- Convexity of the lower-envelope halfspace intersection in `(y, w)`. -/
theorem convex_isSoftThreshLowerEnvelope (a lb ub : ι → ℝ) (lam : ℝ) :
    Convex ℝ {p : (ι → ℝ) × ℝ | IsSoftThreshLowerEnvelope a lb ub lam p.1 p.2} := by
  rintro ⟨y₁, w₁⟩ h₁ ⟨y₂, w₂⟩ h₂ s t hs ht hst
  have hu₁ : (y₁, -w₁) ∈ {p : (ι → ℝ) × ℝ | IsSoftThreshUpperEnvelope (-a) lb ub lam p.1 p.2} := h₁
  have hu₂ : (y₂, -w₂) ∈ {p : (ι → ℝ) × ℝ | IsSoftThreshUpperEnvelope (-a) lb ub lam p.1 p.2} := h₂
  have hcomb := convex_isSoftThreshUpperEnvelope (-a) lb ub lam hu₁ hu₂ hs ht hst
  change IsSoftThreshUpperEnvelope (-a) lb ub lam (s • y₁ + t • y₂) (s * (-w₁) + t * (-w₂)) at hcomb
  change IsSoftThreshUpperEnvelope (-a) lb ub lam (s • y₁ + t • y₂) (-(s * w₁ + t * w₂))
  rwa [show -(s * w₁ + t * w₂) = s * (-w₁) + t * (-w₂) by ring]

/-- Convexity of the soft-thresholding hull polytope in `(y, w)`. -/
theorem convex_isSoftThreshHullPolytope (a lb ub : ι → ℝ) (lam : ℝ) :
    Convex ℝ {p : (ι → ℝ) × ℝ | IsSoftThreshHullPolytope a lb ub lam p.1 p.2} := by
  rintro ⟨y₁, w₁⟩ ⟨hb₁, hu₁, hl₁⟩ ⟨y₂, w₂⟩ ⟨hb₂, hu₂, hl₂⟩ s t hs ht hst
  exact ⟨convex_box lb ub hb₁ hb₂ hs ht hst,
    convex_isSoftThreshUpperEnvelope a lb ub lam hu₁ hu₂ hs ht hst,
    convex_isSoftThreshLowerEnvelope a lb ub lam hl₁ hl₂ hs ht hst⟩

end EnvelopesAndPolytope

/-! ### Soundness of the polyhedral relaxation -/

section Soundness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every point on the graph of `softThreshold lam (dotProduct a ·)` over `box lb ub` satisfies
`IsSoftThreshUpperEnvelope` for `0 < lam`. -/
theorem isSoftThreshUpperEnvelope_softThreshold {a lb ub y : ι → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hy : y ∈ box lb ub) :
    IsSoftThreshUpperEnvelope a lb ub lam y (softThreshold lam (dotProduct a y)) := by
  refine ⟨softThreshold_le_add hlam.le (dotProduct a y), ?_, ?_, ?_⟩
  · intro hmax
    calc softThreshold lam (dotProduct a y)
        ≤ relu (dotProduct a y - lam) := softThreshold_le_relu_sub hlam.le _
      _ = 0 := relu_of_nonpos (by linarith [dotProduct_le_boxMax a hy])
  · intro I hI
    change softThreshold lam (dotProduct a y) ≤ softSecant a lb ub lam y I
    by_cases hge : lam ≤ dotProduct a y
    · rw [softThreshold_of_ge hlam.le hge]
      have hpos : 0 < subsetLowerBound a lb ub I + lam := by linarith
      have hdiff := softSecant_sub_dotProduct_sub a lb ub y hpos
      have hnonneg : 0 ≤ (2 * lam / (subsetLowerBound a lb ub I + lam)) *
          (subsetLowerBound a lb ub I - softComplRes a lb ub y I) :=
        mul_nonneg (div_nonneg (by linarith) hpos.le)
          (by linarith [softComplRes_le_subsetLowerBound a hy I])
      linarith
    · by_cases hle_neg : dotProduct a y ≤ -lam
      · rw [softThreshold_of_le_neg hlam.le hle_neg]
        rcases max_zero_add_le_softSecant hlam.le hy hI with h0 | hadd <;> linarith
      · rw [softThreshold_of_mem_Icc (by linarith) (by linarith)]
        rcases max_zero_add_le_softSecant hlam.le hy hI with h0 | hadd <;> linarith
  · intro I o ho hI hIo
    obtain ⟨_, _, _, hneo⟩ := nondegenerate_of_subsetLowerBound_insert_lt (hIo.trans_le hI)
    rw [div_upperCorner_sub_lowerCorner_mul_eq a lb ub y hneo]
    refine (softThreshold_le_relu_sub hlam.le _).trans (relu_le_iff.mpr ⟨?_, ?_⟩)
    · rw [dotProduct_eq_subsetLowerBound_add a lb ub y I]
      have hterm : -(a o * (y o - upperCorner a lb ub o)) ≤
          ∑ j ∈ Iᶜ, -(a j * (y j - upperCorner a lb ub j)) :=
        Finset.single_le_sum (fun j _ ↦ neg_nonneg.mpr (mul_sub_upperCorner_nonpos a hy j))
          (Finset.mem_compl.mpr ho)
      rw [Finset.sum_neg_distrib] at hterm
      have h_o : (subsetLowerBound a lb ub I - lam) * (1 - normCoord a lb ub y o) ≤
          -(a o * (y o - upperCorner a lb ub o)) := by
        rw [mul_sub_upperCorner_eq_neg_abs_mul_one_sub_normCoord a hy o, neg_neg,
          ← subsetLowerBound_sub_insert_eq_abs a lb ub ho]
        exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (normCoord_le_one a hy o))
      linarith
    · exact add_nonneg (softActSum_nonneg a hy I)
        (mul_nonneg (by linarith) (normCoord_nonneg a hy o))

/-- Every point on the graph of `softThreshold lam (dotProduct a ·)` over `box lb ub` satisfies
`IsSoftThreshLowerEnvelope` for `0 < lam`. -/
theorem isSoftThreshLowerEnvelope_softThreshold {a lb ub y : ι → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hy : y ∈ box lb ub) :
    IsSoftThreshLowerEnvelope a lb ub lam y (softThreshold lam (dotProduct a y)) := by
  rw [isSoftThreshLowerEnvelope_def, ← softThreshold_neg hlam.le, ← neg_dotProduct]
  exact isSoftThreshUpperEnvelope_softThreshold hlam hy

/-- Every point on the graph of `softThreshold lam (dotProduct a ·)` over `box lb ub` belongs to
`IsSoftThreshHullPolytope` for `0 < lam`. -/
theorem isSoftThreshHullPolytope_softThreshold {a lb ub y : ι → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hy : y ∈ box lb ub) :
    IsSoftThreshHullPolytope a lb ub lam y (softThreshold lam (dotProduct a y)) :=
  ⟨hy, isSoftThreshUpperEnvelope_softThreshold hlam hy,
    isSoftThreshLowerEnvelope_softThreshold hlam hy⟩

/-- Soundness on the graph: `graphOnBox a lb ub (softThreshold lam)` is contained in
`IsSoftThreshHullPolytope` whenever `0 < lam`. -/
theorem graphOnBox_softThreshold_subset_isSoftThreshHullPolytope {a lb ub : ι → ℝ} {lam : ℝ}
    (hlam : 0 < lam) :
    graphOnBox a lb ub (softThreshold lam) ⊆
      {p : (ι → ℝ) × ℝ | IsSoftThreshHullPolytope a lb ub lam p.1 p.2} := by
  rintro ⟨y, w⟩ ⟨hy, hw⟩; dsimp only at hy hw; rw [Set.mem_ofPred_eq, hw]
  exact isSoftThreshHullPolytope_softThreshold hlam hy

/-- Soundness on the convex hull: `convexHull ℝ (graphOnBox a lb ub (softThreshold lam))` is
contained in `IsSoftThreshHullPolytope` whenever `0 < lam`. -/
theorem convexHull_graphOnBox_softThreshold_subset {a lb ub : ι → ℝ} {lam : ℝ} (hlam : 0 < lam) :
    convexHull ℝ (graphOnBox a lb ub (softThreshold lam)) ⊆
      {p : (ι → ℝ) × ℝ | IsSoftThreshHullPolytope a lb ub lam p.1 p.2} :=
  convexHull_min (graphOnBox_softThreshold_subset_isSoftThreshHullPolytope hlam)
    (convex_isSoftThreshHullPolytope a lb ub lam)

end Soundness

/-! ### Completeness and exact polyhedral convex hull -/

section Completeness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma softSecant_insert_sub {a lb ub y : ι → ℝ} {lam : ℝ} (hy : y ∈ box lb ub)
    {I : Finset ι} {j : ι} (hj : j ∉ I) (hposI : 0 < subsetLowerBound a lb ub I + lam)
    (hposJ : 0 < subsetLowerBound a lb ub (insert j I) + lam) :
    softSecant a lb ub lam y (insert j I) - softSecant a lb ub lam y I =
      (2 * lam * (|a j| * (ub j - lb j)) / (subsetLowerBound a lb ub (insert j I) + lam)) *
        (normCoord a lb ub y j - softRatio a lb ub lam y I) ∧
    softSecant a lb ub lam y (insert j I) - softSecant a lb ub lam y I =
      (2 * lam * (|a j| * (ub j - lb j)) / (subsetLowerBound a lb ub I + lam)) *
        (normCoord a lb ub y j - softRatio a lb ub lam y (insert j I)) := by
  set c := |a j| * (ub j - lb j); set z := normCoord a lb ub y j
  have hl : subsetLowerBound a lb ub (insert j I) = subsetLowerBound a lb ub I - c := by
    linarith [subsetLowerBound_sub_insert_eq_abs a lb ub hj]
  have hA : softActSum a lb ub y (insert j I) = softActSum a lb ub y I + c * z := by
    simp only [softActSum, Finset.sum_insert hj]
    linarith [mul_sub_lowerCorner_eq_abs_mul_normCoord a hy j]
  have hB : softComplRes a lb ub y (insert j I) = softComplRes a lb ub y I - c * z := by
    linarith [softActSum_add_softComplRes a lb ub y I,
      softActSum_add_softComplRes a lb ub y (insert j I), hA]
  have hneI : subsetLowerBound a lb ub I + lam ≠ 0 := hposI.ne'
  have hneJ : subsetLowerBound a lb ub I - c + lam ≠ 0 := by rw [← hl]; exact hposJ.ne'
  simp only [softSecant, softRatio, hA, hB, hl]
  constructor <;> { field_simp [hneI, hneJ]; ring }

private lemma inactive_softSecant_insert_eq {a lb ub y : ι → ℝ} {lam : ℝ} (hy : y ∈ box lb ub)
    {I : Finset ι} {j : ι} (hj : j ∉ I)
    (hinact : a j = 0 ∨ upperCorner a lb ub j = lowerCorner a lb ub j) :
    softRatio a lb ub lam y (insert j I) = softRatio a lb ub lam y I ∧
      softSecant a lb ub lam y (insert j I) = softSecant a lb ub lam y I := by
  have hc0 : |a j| * (ub j - lb j) = 0 := by
    rcases hinact with ha0 | heq
    · simp [ha0]
    · rw [(upperCorner_eq_lowerCorner_iff a lb ub j).mp heq, sub_self, mul_zero]
  have hl : subsetLowerBound a lb ub (insert j I) = subsetLowerBound a lb ub I := by
    linarith [subsetLowerBound_sub_insert_eq_abs a lb ub hj]
  have hA : softActSum a lb ub y (insert j I) = softActSum a lb ub y I := by
    simp only [softActSum, Finset.sum_insert hj,
      mul_sub_lowerCorner_eq_abs_mul_normCoord a hy j, hc0, zero_mul, zero_add]
  have hB : softComplRes a lb ub y (insert j I) = softComplRes a lb ub y I := by
    linarith [softActSum_add_softComplRes a lb ub y I,
      softActSum_add_softComplRes a lb ub y (insert j I), hA]
  exact ⟨by simp only [softRatio, hB, hl], by simp only [softSecant, hA, hB, hl]⟩

private lemma mem_convexHull_of_cross_split {a lb ub y : ι → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hy : y ∈ box lb ub) {e : Fin (Fintype.card ι) ≃ ι} (he : IsActiveSorted a lb ub y e)
    (k : Fin (Fintype.card ι))
    (hk_ge : lam ≤ subsetLowerBound a lb ub (prefixFinset e k.val))
    (hk_lt : subsetLowerBound a lb ub (prefixFinset e (k.val + 1)) < lam)
    (hB_ge : normCoord a lb ub y (e k) * (subsetLowerBound a lb ub (prefixFinset e k.val) + lam) ≤
      softComplRes a lb ub y (prefixFinset e k.val) + lam) :
    (y, softCross a lb ub lam y (prefixFinset e k.val) (e k)) ∈
      convexHull ℝ (graphOnBox a lb ub (softThreshold lam)) := by
  obtain ⟨_, hao, _, hneo⟩ :=
    nondegenerate_of_subsetLowerBound_insert_lt ((prefixFinset_succ e k) ▸ hk_lt.trans_le hk_ge)
  set S_k := prefixFinset e k.val; set S_k1 := prefixFinset e (k.val + 1)
  set μ := normCoord a lb ub y (e k)
  have hμ0 : 0 ≤ μ := normCoord_nonneg a hy (e k)
  have hμ1 : μ ≤ 1 := normCoord_le_one a hy (e k)
  have hW_eq : softCross a lb ub lam y S_k (e k) =
      softActSum a lb ub y S_k + (subsetLowerBound a lb ub S_k - lam) * μ := by
    simp only [softCross, μ, div_upperCorner_sub_lowerCorner_mul_eq a lb ub y hneo]
  have hsep_k1 : ∀ i ∈ S_k1, a i ≠ 0 → upperCorner a lb ub i ≠ lowerCorner a lb ub i →
      normCoord a lb ub y i ≤ μ := fun i hi hai hnei ↦ by
    have hlt := (mem_prefixFinset e (k.val + 1) i).mp hi
    simpa [μ] using he (e.symm i) k (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hlt))
      (by simpa using hai) (by simpa using hnei) hao hneo
  have hsep_k := fun i hi ↦ hsep_k1 i (prefixFinset_mono e (Nat.le_succ k.val) hi)
  have hsep_kc : ∀ j ∈ S_kᶜ, a j ≠ 0 → upperCorner a lb ub j ≠ lowerCorner a lb ub j →
      μ ≤ normCoord a lb ub y j := fun j hj haj hnej ↦ by
    have hj_not : j ∉ prefixFinset e k.val := Finset.mem_compl.mp hj
    have hge : k.val ≤ (e.symm j).val := not_lt.mp (by rwa [← mem_prefixFinset e k.val j])
    simpa [μ] using he k (e.symm j) (Fin.mk_le_mk.mpr hge) hao hneo
      (by simpa using haj) (by simpa using hnej)
  rcases eq_or_lt_of_le hμ0 with hμ_zero | hμ_pos
  · have hA_k1 : softActSum a lb ub y S_k1 = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [mul_sub_lowerCorner_eq_abs_mul_normCoord a hy i]
      by_cases hai : a i = 0
      · simp [hai]
      · by_cases hnei : upperCorner a lb ub i = lowerCorner a lb ub i
        · rw [(upperCorner_eq_lowerCorner_iff a lb ub i).mp hnei]; simp
        · rw [le_antisymm ((hsep_k1 i hi hai hnei).trans hμ_zero.symm.le)
            (normCoord_nonneg a hy i), mul_zero]
    have hA_k : softActSum a lb ub y S_k = 0 := le_antisymm
      (hA_k1 ▸ Finset.sum_le_sum_of_subset_of_nonneg (prefixFinset_mono e (Nat.le_succ k.val))
        fun i _ _ ↦ mul_sub_lowerCorner_nonneg a hy i) (softActSum_nonneg a hy S_k)
    have hdot_le : dotProduct a y ≤ lam := by
      linarith [softActSum_add_softComplRes a lb ub y S_k1,
        softComplRes_le_subsetLowerBound a hy S_k1]
    have hdot_ge : -lam ≤ dotProduct a y := by
      rw [← hμ_zero, zero_mul] at hB_ge
      linarith [softActSum_add_softComplRes a lb ub y S_k]
    rw [hW_eq, ← hμ_zero, hA_k, mul_zero, add_zero]
    exact subset_convexHull ℝ _ ⟨hy, (softThreshold_of_mem_Icc hdot_ge hdot_le).symm⟩
  · rcases eq_or_lt_of_le hμ1 with hμ_one | hμ_lt_one
    · rw [hμ_one, one_mul] at hB_ge
      have hB_eq : softComplRes a lb ub y S_k = subsetLowerBound a lb ub S_k :=
        le_antisymm (softComplRes_le_subsetLowerBound a hy S_k) (by linarith)
      have hdot_eq : dotProduct a y = softActSum a lb ub y S_k + subsetLowerBound a lb ub S_k := by
        rw [← softActSum_add_softComplRes a lb ub y S_k, hB_eq]
      rw [hW_eq, hμ_one, mul_one]
      refine subset_convexHull ℝ _ ⟨hy, ?_⟩
      rw [softThreshold_of_ge hlam.le (by linarith [softActSum_nonneg a hy S_k])]; linarith
    · have h_up : μ * dotProduct a (upperSplit a lb ub y μ) =
          μ * subsetLowerBound a lb ub S_k + softActSum a lb ub y S_k :=
        mul_dotProduct_upperSplit_of_split a hy hμ_pos hsep_k hsep_kc
      have hdot₁_ge : lam ≤ dotProduct a (upperSplit a lb ub y μ) :=
        le_of_mul_le_mul_left (by nlinarith [softActSum_nonneg a hy S_k]) hμ_pos
      have h_lo_le : dotProduct a (lowerSplit a lb ub y μ) ≤ lam :=
        (dotProduct_lowerSplit_le_subsetLowerBound a hy hμ_lt_one hsep_k1).trans hk_lt.le
      have h_lo_eq := one_sub_mul_dotProduct_lowerSplit_of_split a hy hμ_lt_one hsep_k hsep_kc
      have hdot₀_ge : -lam ≤ dotProduct a (lowerSplit a lb ub y μ) := by
        refine le_of_mul_le_mul_left (a := 1 - μ) ?_ (sub_pos.mpr hμ_lt_one)
        simp only [softComplRes] at hB_ge; linarith
      refine mem_convexHull_graphOnBox_of_split (lowerSplit_mem_box hy hμ_lt_one)
        (upperSplit_mem_box hy hμ_pos) hμ_pos.le hμ_lt_one.le
        (convex_combo_lowerSplit_upperSplit a lb ub y hμ_pos hμ_lt_one) ?_
      rw [softThreshold_of_mem_Icc hdot₀_ge h_lo_le, softThreshold_of_ge hlam.le hdot₁_ge, hW_eq]
      linarith

private lemma mem_convexHull_of_secant_split {a lb ub y : ι → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hy : y ∈ box lb ub) {I : Finset ι} (hI_ge : lam ≤ subsetLowerBound a lb ub I)
    (hV_lt : softSecant a lb ub lam y I < dotProduct a y + lam)
    (hsep_I : ∀ i ∈ I, a i ≠ 0 → upperCorner a lb ub i ≠ lowerCorner a lb ub i →
      normCoord a lb ub y i ≤ softRatio a lb ub lam y I)
    (hsep_Ic : ∀ j ∈ Iᶜ, a j ≠ 0 → upperCorner a lb ub j ≠ lowerCorner a lb ub j →
      softRatio a lb ub lam y I ≤ normCoord a lb ub y j) :
    (y, softSecant a lb ub lam y I) ∈
      convexHull ℝ (graphOnBox a lb ub (softThreshold lam)) := by
  have hpos : 0 < subsetLowerBound a lb ub I + lam := by linarith
  set μ := softRatio a lb ub lam y I
  have hμ_pos : 0 < μ := by nlinarith [softSecant_sub_dotProduct_add a lb ub y hpos]
  have hμ_le_one : μ ≤ 1 :=
    (div_le_one hpos).mpr (by linarith [softComplRes_le_subsetLowerBound a hy I])
  rcases eq_or_lt_of_le hμ_le_one with hμ_one | hμ_lt_one
  · have hB_eq : softComplRes a lb ub y I = subsetLowerBound a lb ub I := by
      linarith [(div_eq_one_iff_eq hpos.ne').mp hμ_one]
    have hdot_eq : dotProduct a y = softActSum a lb ub y I + subsetLowerBound a lb ub I := by
      rw [← softActSum_add_softComplRes a lb ub y I, hB_eq]
    have hV_eq : softSecant a lb ub lam y I = dotProduct a y - lam := by
      simp only [softSecant, hB_eq, div_mul_cancel₀ _ hpos.ne']; linarith
    rw [hV_eq]
    exact subset_convexHull ℝ _
      ⟨hy, (softThreshold_of_ge hlam.le (by linarith [softActSum_nonneg a hy I])).symm⟩
  · have h_up : μ * dotProduct a (upperSplit a lb ub y μ) =
        μ * subsetLowerBound a lb ub I + softActSum a lb ub y I :=
      mul_dotProduct_upperSplit_of_split a hy hμ_pos hsep_I hsep_Ic
    have hdot₁_ge : lam ≤ dotProduct a (upperSplit a lb ub y μ) :=
      le_of_mul_le_mul_left (by nlinarith [softActSum_nonneg a hy I]) hμ_pos
    have h_lo_eq := one_sub_mul_dotProduct_lowerSplit_of_split a hy hμ_lt_one hsep_I hsep_Ic
    have hμ_prod : μ * (subsetLowerBound a lb ub I + lam) = softComplRes a lb ub y I + lam :=
      div_mul_cancel₀ _ hpos.ne'
    have hdot₀_eq : dotProduct a (lowerSplit a lb ub y μ) = -lam := by
      refine mul_left_cancel₀ (sub_pos.mpr hμ_lt_one).ne' ?_
      simp only [softComplRes] at hμ_prod; linarith
    refine mem_convexHull_graphOnBox_of_split (lowerSplit_mem_box hy hμ_lt_one)
      (upperSplit_mem_box hy hμ_pos) hμ_pos.le hμ_lt_one.le
      (convex_combo_lowerSplit_upperSplit a lb ub y hμ_pos hμ_lt_one) ?_
    rw [hdot₀_eq, softThreshold_of_mem_Icc le_rfl (by linarith), mul_zero, zero_add,
      softThreshold_of_ge hlam.le hdot₁_ge,
      show softSecant a lb ub lam y I =
        softActSum a lb ub y I + (subsetLowerBound a lb ub I - lam) * μ by
        simp only [softSecant, μ, softRatio]; ring]
    linarith

private lemma prefix_sep_left {a lb ub y : ι → ℝ} {lam w_hi : ℝ} (hlam : 0 < lam)
    (hy : y ∈ box lb ub) {e : Fin (Fintype.card ι) ≃ ι} (he : IsActiveSorted a lb ub y e)
    {k : ℕ} (hk_lt_n : k < Fintype.card ι)
    (hl_ge : ∀ r ≤ k, lam ≤ subsetLowerBound a lb ub (prefixFinset e r))
    (hw_hi_le_V : ∀ r ≤ k, w_hi ≤ softSecant a lb ub lam y (prefixFinset e r)) :
    ∀ r ≤ k, w_hi = softSecant a lb ub lam y (prefixFinset e r) →
      ∀ i ∈ prefixFinset e r, a i ≠ 0 → upperCorner a lb ub i ≠ lowerCorner a lb ub i →
        normCoord a lb ub y i ≤ softRatio a lb ub lam y (prefixFinset e r) := by
  have hlu := le_of_mem_box hy
  intro r
  induction r with
  | zero => intro _ _ i hi; rw [prefixFinset_zero] at hi; exact False.elim (by simp at hi)
  | succ m ih =>
    intro hm1 hVm1 i hi hai hnei
    let mFin : Fin (Fintype.card ι) := ⟨m, lt_of_lt_of_le hm1 hk_lt_n.le⟩
    have hsucc_m := prefixFinset_succ e mFin
    have hj_not := apply_notMem_prefixFinset e mFin
    by_cases hinact : a (e mFin) = 0 ∨
        upperCorner a lb ub (e mFin) = lowerCorner a lb ub (e mFin)
    · obtain ⟨hrat_eq, hV_eq⟩ := inactive_softSecant_insert_eq (lam := lam) hy hj_not hinact
      rw [← hsucc_m] at hrat_eq hV_eq
      have hi_ne : i ≠ e mFin := by
        rintro rfl; exact hinact.elim hai hnei
      rw [hsucc_m] at hi; rw [hrat_eq]
      exact ih (Nat.le_of_succ_le hm1) (hVm1.trans hV_eq) i
        (Finset.mem_of_mem_insert_of_ne hi hi_ne) hai hnei
    · push Not at hinact
      have hpos_m : 0 < subsetLowerBound a lb ub (prefixFinset e m) + lam := by
        linarith [hl_ge m (Nat.le_of_succ_le hm1)]
      have hpos_m1 : 0 < subsetLowerBound a lb ub (insert (e mFin) (prefixFinset e m)) + lam := by
        rw [← hsucc_m]; linarith [hl_ge (m + 1) hm1]
      have hstep := (softSecant_insert_sub hy hj_not hpos_m hpos_m1).2
      rw [← hsucc_m] at hstep
      have hle_zero : softSecant a lb ub lam y (prefixFinset e (m + 1)) -
          softSecant a lb ub lam y (prefixFinset e m) ≤ 0 := by
        linarith [hw_hi_le_V m (Nat.le_of_succ_le hm1)]
      have hlb_lt : lb (e mFin) < ub (e mFin) := lt_of_le_of_ne (hlu (e mFin))
        ((upperCorner_eq_lowerCorner_iff a lb ub (e mFin)).not.mp hinact.2)
      have hfac_pos : 0 < 2 * lam * (|a (e mFin)| * (ub (e mFin) - lb (e mFin))) /
          (subsetLowerBound a lb ub (prefixFinset e m) + lam) :=
        div_pos (mul_pos (by linarith) (mul_pos (abs_pos.mpr hinact.1) (sub_pos.mpr hlb_lt))) hpos_m
      have hz_m_le : normCoord a lb ub y (e mFin) ≤
          softRatio a lb ub lam y (prefixFinset e (m + 1)) := by nlinarith
      have hlt_fin := (mem_prefixFinset e (m + 1) i).mp hi
      have hle_i_m : normCoord a lb ub y i ≤ normCoord a lb ub y (e mFin) := by
        simpa using he (e.symm i) mFin (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hlt_fin))
          (by simpa using hai) (by simpa using hnei) hinact.1 hinact.2
      exact hle_i_m.trans hz_m_le

private lemma prefix_sep_right {a lb ub y : ι → ℝ} {lam w_hi : ℝ} (hlam : 0 < lam)
    (hy : y ∈ box lb ub) {e : Fin (Fintype.card ι) ≃ ι} (he : IsActiveSorted a lb ub y e)
    (k : Fin (Fintype.card ι)) (hao_k : a (e k) ≠ 0)
    (hneo_k : upperCorner a lb ub (e k) ≠ lowerCorner a lb ub (e k))
    (hl_ge : ∀ r ≤ k.val, lam ≤ subsetLowerBound a lb ub (prefixFinset e r))
    (hw_hi_le_V : ∀ r ≤ k.val, w_hi ≤ softSecant a lb ub lam y (prefixFinset e r))
    (hμk_le_zo : w_hi = softSecant a lb ub lam y (prefixFinset e k.val) →
      softRatio a lb ub lam y (prefixFinset e k.val) ≤ normCoord a lb ub y (e k)) :
    ∀ d r : ℕ, r + d = k.val → w_hi = softSecant a lb ub lam y (prefixFinset e r) →
      ∀ j ∈ (prefixFinset e r)ᶜ, a j ≠ 0 → upperCorner a lb ub j ≠ lowerCorner a lb ub j →
        softRatio a lb ub lam y (prefixFinset e r) ≤ normCoord a lb ub y j := by
  have hlu := le_of_mem_box hy
  intro d
  induction d with
  | zero =>
    intro r hrd hVr j hj haj hnej; rw [Nat.add_zero] at hrd; subst hrd
    have hj_not : j ∉ prefixFinset e k.val := Finset.mem_compl.mp hj
    have hge_fin : k.val ≤ (e.symm j).val := not_lt.mp (by rwa [← mem_prefixFinset e k.val j])
    have hzo_le : normCoord a lb ub y (e k) ≤ normCoord a lb ub y j := by
      simpa using he k (e.symm j) (Fin.mk_le_mk.mpr hge_fin) hao_k hneo_k
        (by simpa using haj) (by simpa using hnej)
    exact (hμk_le_zo hVr).trans hzo_le
  | succ d' ih =>
    intro r hrd hVr j hj haj hnej
    have hr_lt_k : r < k.val := by omega
    let rFin : Fin (Fintype.card ι) := ⟨r, hr_lt_k.trans k.isLt⟩
    have hsucc_r := prefixFinset_succ e rFin
    have hj_not_r := apply_notMem_prefixFinset e rFin
    by_cases hinact : a (e rFin) = 0 ∨
        upperCorner a lb ub (e rFin) = lowerCorner a lb ub (e rFin)
    · obtain ⟨hrat_eq, hV_eq⟩ := inactive_softSecant_insert_eq (lam := lam) hy hj_not_r hinact
      rw [← hsucc_r] at hrat_eq hV_eq
      have hj_ne : j ≠ e rFin := by rintro rfl; exact hinact.elim haj hnej
      have hj_c1 : j ∈ (prefixFinset e (r + 1))ᶜ := by
        rw [Finset.mem_compl, hsucc_r, Finset.mem_insert, not_or]
        exact ⟨hj_ne, Finset.mem_compl.mp hj⟩
      rw [← hrat_eq]
      exact ih (r + 1) (by omega) (hVr.trans hV_eq.symm) j hj_c1 haj hnej
    · push Not at hinact
      have hpos_r : 0 < subsetLowerBound a lb ub (prefixFinset e r) + lam := by
        linarith [hl_ge r hr_lt_k.le]
      have hpos_r1 : 0 < subsetLowerBound a lb ub (insert (e rFin) (prefixFinset e r)) + lam := by
        rw [← hsucc_r]; linarith [hl_ge (r + 1) hr_lt_k]
      have hstep := (softSecant_insert_sub hy hj_not_r hpos_r hpos_r1).1
      rw [← hsucc_r] at hstep
      have hge_zero : 0 ≤ softSecant a lb ub lam y (prefixFinset e (r + 1)) -
          softSecant a lb ub lam y (prefixFinset e r) := by
        linarith [hw_hi_le_V (r + 1) hr_lt_k]
      have hlb_lt : lb (e rFin) < ub (e rFin) := lt_of_le_of_ne (hlu (e rFin))
        ((upperCorner_eq_lowerCorner_iff a lb ub (e rFin)).not.mp hinact.2)
      have hfac_pos : 0 < 2 * lam * (|a (e rFin)| * (ub (e rFin) - lb (e rFin))) /
          (subsetLowerBound a lb ub (prefixFinset e (r + 1)) + lam) :=
        div_pos (mul_pos (by linarith) (mul_pos (abs_pos.mpr hinact.1) (sub_pos.mpr hlb_lt)))
          (by rwa [← hsucc_r] at hpos_r1)
      have hμ_le_zr : softRatio a lb ub lam y (prefixFinset e r) ≤
          normCoord a lb ub y (e rFin) := by nlinarith
      have hj_not : j ∉ prefixFinset e r := Finset.mem_compl.mp hj
      have hge_fin : r ≤ (e.symm j).val := not_lt.mp (by rwa [← mem_prefixFinset e r j])
      have hzr_le : normCoord a lb ub y (e rFin) ≤ normCoord a lb ub y j := by
        simpa using he rFin (e.symm j) (Fin.mk_le_mk.mpr hge_fin) hinact.1 hinact.2
          (by simpa using haj) (by simpa using hnej)
      exact hμ_le_zr.trans hzr_le

private lemma exists_ge_mem_convexHull_of_crossing {a lb ub y : ι → ℝ} {lam w : ℝ} (hlam : 0 < lam)
    (hy : y ∈ box lb ub) {e : Fin (Fintype.card ι) ≃ ι} (he : IsActiveSorted a lb ub y e)
    (k : Fin (Fintype.card ι))
    (hk_ge : lam ≤ subsetLowerBound a lb ub (prefixFinset e k.val))
    (hk_succ_lt : subsetLowerBound a lb ub (prefixFinset e (k.val + 1)) < lam)
    (hw_add : w ≤ dotProduct a y + lam)
    (hw_V : ∀ r ≤ Fintype.card ι, lam ≤ subsetLowerBound a lb ub (prefixFinset e r) →
      w ≤ softSecant a lb ub lam y (prefixFinset e r))
    (hw_Wk : w ≤ softCross a lb ub lam y (prefixFinset e k.val) (e k)) :
    ∃ w_hi, w ≤ w_hi ∧ (y, w_hi) ∈ convexHull ℝ (graphOnBox a lb ub (softThreshold lam)) := by
  have hlu := le_of_mem_box hy
  obtain ⟨_, hao_k, _, hneo_k⟩ := nondegenerate_of_subsetLowerBound_insert_lt
    ((prefixFinset_succ e k) ▸ hk_succ_lt.trans_le hk_ge)
  have hl_ge : ∀ r ≤ k.val, lam ≤ subsetLowerBound a lb ub (prefixFinset e r) :=
    fun r hr ↦ hk_ge.trans (subsetLowerBound_anti a hlu (prefixFinset_mono e hr))
  have hne_range : (Finset.range (k.val + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k.val)⟩
  set vInf := Finset.inf' (Finset.range (k.val + 1)) hne_range
    (fun r ↦ softSecant a lb ub lam y (prefixFinset e r))
  set w_hi := min (dotProduct a y + lam)
    (min (softCross a lb ub lam y (prefixFinset e k.val) (e k)) vInf)
  have hw_le_vInf : w ≤ vInf := Finset.le_inf' _ _ fun r hr ↦ by
    have hrk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact hw_V r (hrk.trans k.isLt.le) (hl_ge r hrk)
  have hw_hi_le_V : ∀ r ≤ k.val, w_hi ≤ softSecant a lb ub lam y (prefixFinset e r) :=
    fun r hr ↦ (min_le_right _ _).trans ((min_le_right _ _).trans
      (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))))
  have hw_hi_le_W : w_hi ≤ softCross a lb ub lam y (prefixFinset e k.val) (e k) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hw_hi_le_add : w_hi ≤ dotProduct a y + lam := min_le_left _ _
  refine ⟨w_hi, le_min hw_add (le_min hw_Wk hw_le_vInf), ?_⟩
  rcases eq_or_lt_of_le hw_hi_le_add with h_att_add | h_lt_add
  · have hle_V0 := hw_hi_le_V 0 (Nat.zero_le k.val)
    rw [h_att_add, prefixFinset_zero] at hle_V0
    have hpos0 : 0 < subsetLowerBound a lb ub ∅ + lam := by
      have hl0 := hl_ge 0 (Nat.zero_le k.val); rw [prefixFinset_zero] at hl0; linarith
    have hB0 : softComplRes a lb ub y ∅ = dotProduct a y := by
      simpa [softActSum] using softActSum_add_softComplRes a lb ub y ∅
    have hdiff0 := softSecant_sub_dotProduct_add a lb ub y hpos0
    have hdot_le_neg : dotProduct a y ≤ -lam := by
      have hrat_nonpos : softRatio a lb ub lam y ∅ ≤ 0 := by nlinarith
      have hnum : softComplRes a lb ub y ∅ + lam ≤ 0 := by
        by_contra! hgt
        exact not_lt.mpr hrat_nonpos (div_pos hgt hpos0)
      linarith
    rw [h_att_add]
    exact subset_convexHull ℝ _ ⟨hy, (softThreshold_of_le_neg hlam.le hdot_le_neg).symm⟩
  · by_cases h_att_W : w_hi = softCross a lb ub lam y (prefixFinset e k.val) (e k) ∧
        normCoord a lb ub y (e k) *
          (subsetLowerBound a lb ub (prefixFinset e k.val) + lam) ≤
          softComplRes a lb ub y (prefixFinset e k.val) + lam
    · rw [h_att_W.1]; exact mem_convexHull_of_cross_split hlam hy he k hk_ge hk_succ_lt h_att_W.2
    · have hpos_k : 0 < subsetLowerBound a lb ub (prefixFinset e k.val) + lam := by linarith
      have hWV_diff : softCross a lb ub lam y (prefixFinset e k.val) (e k) -
          softSecant a lb ub lam y (prefixFinset e k.val) =
          (subsetLowerBound a lb ub (prefixFinset e k.val) - lam) *
            (normCoord a lb ub y (e k) - softRatio a lb ub lam y (prefixFinset e k.val)) := by
        simp only [softCross, div_upperCorner_sub_lowerCorner_mul_eq a lb ub y hneo_k,
          softSecant, softRatio]; ring
      have hex_V : ∃ r ≤ k.val, w_hi = softSecant a lb ub lam y (prefixFinset e r) := by
        rcases min_cases (dotProduct a y + lam)
          (min (softCross a lb ub lam y (prefixFinset e k.val) (e k)) vInf) with h1 | h2
        · linarith [h1.1]
        · rcases min_cases (softCross a lb ub lam y (prefixFinset e k.val) (e k)) vInf with hW | hv
          · have hw_eq : w_hi = softCross a lb ub lam y (prefixFinset e k.val) (e k) :=
              h2.1.trans hW.1
            rcases eq_or_lt_of_le hk_ge with hlk_eq | hlk_gt
            · refine ⟨k.val, le_rfl, hw_eq.trans ?_⟩
              rw [← hlk_eq, sub_self, zero_mul] at hWV_diff; linarith
            · exfalso; apply h_att_W; refine ⟨hw_eq, (le_div_iff₀ hpos_k).mp ?_⟩
              change normCoord a lb ub y (e k) ≤ softRatio a lb ub lam y (prefixFinset e k.val)
              have hle := hw_hi_le_V k.val le_rfl; rw [hw_eq] at hle; nlinarith
          · have hv_eq : w_hi = vInf := h2.1.trans hv.1
            obtain ⟨r, hr_mem, hr_eq⟩ := Finset.exists_mem_eq_inf' hne_range
              (fun r ↦ softSecant a lb ub lam y (prefixFinset e r))
            exact ⟨r, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem), hv_eq.trans hr_eq⟩
      have hμk_le_zo : w_hi = softSecant a lb ub lam y (prefixFinset e k.val) →
          softRatio a lb ub lam y (prefixFinset e k.val) ≤ normCoord a lb ub y (e k) := by
        intro hVk_eq
        rcases eq_or_lt_of_le hk_ge with hlk_eq | hlk_gt
        · rw [← hlk_eq, sub_self, zero_mul] at hWV_diff
          have hnot : ¬ (normCoord a lb ub y (e k) *
              (subsetLowerBound a lb ub (prefixFinset e k.val) + lam) ≤
              softComplRes a lb ub y (prefixFinset e k.val) + lam) :=
            fun hle ↦ h_att_W ⟨by linarith, hle⟩
          exact (div_le_iff₀ hpos_k).mpr (not_le.mp hnot).le
        · nlinarith
      obtain ⟨r, hr_le_k, hVr⟩ := hex_V
      rw [hVr]
      exact mem_convexHull_of_secant_split hlam hy (hl_ge r hr_le_k) (hVr ▸ h_lt_add)
        (prefix_sep_left hlam hy he k.isLt hl_ge hw_hi_le_V r hr_le_k hVr)
        (prefix_sep_right hlam hy he k hao_k hneo_k hl_ge hw_hi_le_V hμk_le_zo
          (k.val - r) r (Nat.add_sub_of_le hr_le_k) hVr)

private lemma exists_ge_mem_convexHull_of_prefix {a lb ub y : ι → ℝ} {lam w : ℝ} (hlam : 0 < lam)
    (hy : y ∈ box lb ub) {e : Fin (Fintype.card ι) ≃ ι} (he : IsActiveSorted a lb ub y e)
    (hw_add : w ≤ dotProduct a y + lam)
    (hw_max : boxMax a lb ub ≤ lam → w ≤ 0)
    (hw_V : ∀ r ≤ Fintype.card ι, lam ≤ subsetLowerBound a lb ub (prefixFinset e r) →
      w ≤ softSecant a lb ub lam y (prefixFinset e r))
    (hw_W : ∀ k : Fin (Fintype.card ι),
      lam ≤ subsetLowerBound a lb ub (prefixFinset e k.val) →
      subsetLowerBound a lb ub (prefixFinset e (k.val + 1)) < lam →
      w ≤ softCross a lb ub lam y (prefixFinset e k.val) (e k)) :
    ∃ w_hi, w ≤ w_hi ∧ (y, w_hi) ∈ convexHull ℝ (graphOnBox a lb ub (softThreshold lam)) := by
  by_cases hmax : boxMax a lb ub ≤ lam
  · refine ⟨softThreshold lam (dotProduct a y), ?_, subset_convexHull ℝ _ ⟨hy, rfl⟩⟩
    have hdot_le : dotProduct a y ≤ lam := (dotProduct_le_boxMax a hy).trans hmax
    by_cases hneg : dotProduct a y ≤ -lam
    · rwa [softThreshold_of_le_neg hlam.le hneg]
    · rw [softThreshold_of_mem_Icc (by linarith) hdot_le]; exact hw_max hmax
  · push Not at hmax
    by_cases hmin : lam ≤ boxMin a lb ub
    · refine ⟨softThreshold lam (dotProduct a y), ?_, subset_convexHull ℝ _ ⟨hy, rfl⟩⟩
      rw [softThreshold_of_ge hlam.le (hmin.trans (boxMin_le_dotProduct a hy))]
      have hSn := prefixFinset_eq_univ e le_rfl
      have hw_n := hw_V (Fintype.card ι) le_rfl (by rwa [hSn, subsetLowerBound_univ])
      rw [hSn] at hw_n
      have hB_univ : softComplRes a lb ub y Finset.univ = boxMin a lb ub := by simp [softComplRes]
      have hpos : boxMin a lb ub + lam ≠ 0 := by linarith
      simp only [softSecant, subsetLowerBound_univ, hB_univ, div_mul_cancel₀ _ hpos] at hw_n
      have hA_univ := softActSum_add_softComplRes a lb ub y Finset.univ
      rw [hB_univ] at hA_univ; linarith
    · push Not at hmin
      have hl0 : lam ≤ subsetLowerBound a lb ub (prefixFinset e 0) := by
        rw [prefixFinset_zero, subsetLowerBound_empty_eq_boxMax]; exact hmax.le
      have hln : subsetLowerBound a lb ub (prefixFinset e (Fintype.card ι)) < lam := by
        rwa [prefixFinset_eq_univ e le_rfl, subsetLowerBound_univ]
      obtain ⟨k, _, hk_lt_n, hk_ge, hk_succ_lt⟩ :=
        exists_crossing_between (f := fun r ↦ subsetLowerBound a lb ub (prefixFinset e r))
          (Nat.zero_le (Fintype.card ι)) hl0 hln
      exact exists_ge_mem_convexHull_of_crossing hlam hy he ⟨k, hk_lt_n⟩ hk_ge hk_succ_lt
        hw_add hw_V (hw_W ⟨k, hk_lt_n⟩ hk_ge hk_succ_lt)

private lemma exists_ge_mem_convexHull_of_upperEnvelope {a lb ub y : ι → ℝ} {lam w : ℝ}
    (hlam : 0 < lam) (hy : y ∈ box lb ub) (hu : IsSoftThreshUpperEnvelope a lb ub lam y w) :
    ∃ w_hi, w ≤ w_hi ∧ (y, w_hi) ∈ convexHull ℝ (graphOnBox a lb ub (softThreshold lam)) := by
  obtain ⟨e, hm⟩ := exists_equiv_monotone_normCoord a lb ub y
  refine exists_ge_mem_convexHull_of_prefix hlam hy (isActiveSorted_of_monotone hm)
    hu.1 hu.2.1 (fun r _ hI ↦ hu.2.2.1 (prefixFinset e r) hI) fun k hk_ge hk_lt ↦ ?_
  rw [prefixFinset_succ e k] at hk_lt
  exact hu.2.2.2 (prefixFinset e k.val) (e k) (apply_notMem_prefixFinset e k) hk_ge hk_lt

/-- Completeness: every point in `IsSoftThreshHullPolytope` belongs to
`convexHull ℝ (graphOnBox a lb ub (softThreshold lam))` whenever `0 < lam`. -/
theorem isSoftThreshHullPolytope_subset_convexHull_graphOnBox_softThreshold {a lb ub : ι → ℝ}
    {lam : ℝ} (hlam : 0 < lam) :
    {p : (ι → ℝ) × ℝ | IsSoftThreshHullPolytope a lb ub lam p.1 p.2} ⊆
      convexHull ℝ (graphOnBox a lb ub (softThreshold lam)) := by
  rintro ⟨y, w⟩ ⟨hy, hu, hl⟩
  obtain ⟨w_hi, hw_hi, hmem_hi⟩ := exists_ge_mem_convexHull_of_upperEnvelope hlam hy hu
  obtain ⟨w_neg, hw_neg, hmem_neg⟩ := exists_ge_mem_convexHull_of_upperEnvelope hlam hy hl
  have hmem_lo : (y, -w_neg) ∈ convexHull ℝ (graphOnBox a lb ub (softThreshold lam)) := by
    rwa [mem_convexHull_graphOnBox_neg_iff (softThreshold_neg hlam.le), neg_neg]
  exact mem_convexHull_graphOnBox_of_between hmem_lo hmem_hi (by linarith) hw_hi

/-- Exact halfspace characterization of the convex hull of the box-constrained soft-thresholding
graph for `0 < lam`. -/
theorem mem_convexHull_graphOnBox_softThreshold_iff {a lb ub : ι → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (y : ι → ℝ) (w : ℝ) :
    (y, w) ∈ convexHull ℝ (graphOnBox a lb ub (softThreshold lam)) ↔
      IsSoftThreshHullPolytope a lb ub lam y w :=
  ⟨fun h ↦ convexHull_graphOnBox_softThreshold_subset hlam h,
    fun h ↦ isSoftThreshHullPolytope_subset_convexHull_graphOnBox_softThreshold hlam h⟩

end Completeness

/-! ### Branch simplifications, sign-splitting, and sorted-prefix separation -/

section BranchesAndSeparation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Upper linear branch simplification: when `0 < lam` and `lam ≤ boxMin a lb ub`,
`IsSoftThreshHullPolytope` collapses to `y ∈ box lb ub ∧ w = dotProduct a y - lam`. -/
theorem isSoftThreshHullPolytope_iff_of_le_boxMin {a lb ub : ι → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hmin : lam ≤ boxMin a lb ub) (y : ι → ℝ) (w : ℝ) :
    IsSoftThreshHullPolytope a lb ub lam y w ↔
      y ∈ box lb ub ∧ w = dotProduct a y - lam := by
  constructor
  · rintro ⟨hy, hu, hl⟩
    have hw_lo := (isSoftThreshLowerEnvelope_iff.mp hl).1
    have hw_hi := hu.2.2.1 Finset.univ (by rwa [subsetLowerBound_univ])
    have hpos : boxMin a lb ub + lam ≠ 0 := by linarith
    simp only [Finset.compl_univ, Finset.sum_empty, zero_add, subsetLowerBound_univ,
      div_mul_cancel₀ _ hpos] at hw_hi
    exact ⟨hy, by linarith [dotProduct_eq_boxMin_add a lb ub y]⟩
  · rintro ⟨hy, rfl⟩
    rw [← softThreshold_of_ge hlam.le (hmin.trans (boxMin_le_dotProduct a hy))]
    exact isSoftThreshHullPolytope_softThreshold hlam hy

/-- Upper linear branch simplification for `convexHull ℝ (graphOnBox a lb ub (softThreshold lam))`
when `0 < lam ≤ boxMin a lb ub`. -/
theorem mem_convexHull_graphOnBox_softThreshold_iff_of_le_boxMin {a lb ub : ι → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hmin : lam ≤ boxMin a lb ub) (y : ι → ℝ) (w : ℝ) :
    (y, w) ∈ convexHull ℝ (graphOnBox a lb ub (softThreshold lam)) ↔
      y ∈ box lb ub ∧ w = dotProduct a y - lam :=
  (mem_convexHull_graphOnBox_softThreshold_iff hlam y w).trans
    (isSoftThreshHullPolytope_iff_of_le_boxMin hlam hmin y w)

/-- Lower linear branch simplification: when `0 < lam` and `boxMax a lb ub ≤ -lam`,
`IsSoftThreshHullPolytope` collapses to `y ∈ box lb ub ∧ w = dotProduct a y + lam`. -/
theorem isSoftThreshHullPolytope_iff_of_boxMax_le_neg {a lb ub : ι → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hmax : boxMax a lb ub ≤ -lam) (y : ι → ℝ) (w : ℝ) :
    IsSoftThreshHullPolytope a lb ub lam y w ↔
      y ∈ box lb ub ∧ w = dotProduct a y + lam := by
  rw [← isSoftThreshHullPolytope_neg_iff,
    isSoftThreshHullPolytope_iff_of_le_boxMin hlam (by rw [boxMin_neg]; linarith), neg_dotProduct]
  exact and_congr_right' (by constructor <;> intro h <;> linarith)

/-- Lower linear branch simplification for `convexHull ℝ (graphOnBox a lb ub (softThreshold lam))`
when `0 < lam` and `boxMax a lb ub ≤ -lam`. -/
theorem mem_convexHull_graphOnBox_softThreshold_iff_of_boxMax_le_neg {a lb ub : ι → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hmax : boxMax a lb ub ≤ -lam) (y : ι → ℝ) (w : ℝ) :
    (y, w) ∈ convexHull ℝ (graphOnBox a lb ub (softThreshold lam)) ↔
      y ∈ box lb ub ∧ w = dotProduct a y + lam :=
  (mem_convexHull_graphOnBox_softThreshold_iff hlam y w).trans
    (isSoftThreshHullPolytope_iff_of_boxMax_le_neg hlam hmax y w)

/-- Deadzone branch simplification: when `0 < lam`, `-lam ≤ boxMin a lb ub`, and
`boxMax a lb ub ≤ lam`, `IsSoftThreshHullPolytope` collapses to `y ∈ box lb ub ∧ w = 0`. -/
theorem isSoftThreshHullPolytope_iff_of_neg_le_boxMin_of_boxMax_le {a lb ub : ι → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hmin : -lam ≤ boxMin a lb ub) (hmax : boxMax a lb ub ≤ lam)
    (y : ι → ℝ) (w : ℝ) :
    IsSoftThreshHullPolytope a lb ub lam y w ↔ y ∈ box lb ub ∧ w = 0 := by
  constructor
  · rintro ⟨hy, hu, hl⟩
    exact ⟨hy, le_antisymm (hu.2.1 hmax) ((isSoftThreshLowerEnvelope_iff.mp hl).2.1 hmin)⟩
  · rintro ⟨hy, rfl⟩
    rw [← softThreshold_of_mem_Icc (hmin.trans (boxMin_le_dotProduct a hy))
      ((dotProduct_le_boxMax a hy).trans hmax)]
    exact isSoftThreshHullPolytope_softThreshold hlam hy

/-- Deadzone branch simplification for `convexHull ℝ (graphOnBox a lb ub (softThreshold lam))`
when `0 < lam`, `-lam ≤ boxMin a lb ub`, and `boxMax a lb ub ≤ lam`. -/
theorem mem_convexHull_graphOnBox_softThreshold_iff_of_neg_le_boxMin_of_boxMax_le
    {a lb ub : ι → ℝ} {lam : ℝ} (hlam : 0 < lam) (hmin : -lam ≤ boxMin a lb ub)
    (hmax : boxMax a lb ub ≤ lam) (y : ι → ℝ) (w : ℝ) :
    (y, w) ∈ convexHull ℝ (graphOnBox a lb ub (softThreshold lam)) ↔ y ∈ box lb ub ∧ w = 0 :=
  (mem_convexHull_graphOnBox_softThreshold_iff hlam y w).trans
    (isSoftThreshHullPolytope_iff_of_neg_le_boxMin_of_boxMax_le hlam hmin hmax y w)

/-- Sign-splitting for the upper envelope: whenever `0 ≤ lam`, `y ∈ box lb ub`,
`w ≤ dotProduct a y + lam`, and `w ≤ 0`, every inequality of `IsSoftThreshUpperEnvelope` holds
automatically. -/
theorem isSoftThreshUpperEnvelope_of_nonpos_of_le_add {a lb ub y : ι → ℝ} {lam w : ℝ}
    (hlam : 0 ≤ lam) (hy : y ∈ box lb ub) (hw_add : w ≤ dotProduct a y + lam) (hw0 : w ≤ 0) :
    IsSoftThreshUpperEnvelope a lb ub lam y w := by
  refine ⟨hw_add, fun _ ↦ hw0, fun I hI ↦ ?_, fun I o _ hI hIo ↦ ?_⟩
  · change w ≤ softSecant a lb ub lam y I
    rcases max_zero_add_le_softSecant hlam hy hI with h0 | hadd <;> linarith
  · obtain ⟨_, _, _, hneo⟩ := nondegenerate_of_subsetLowerBound_insert_lt (hIo.trans_le hI)
    rw [div_upperCorner_sub_lowerCorner_mul_eq a lb ub y hneo]
    exact hw0.trans (add_nonneg (softActSum_nonneg a hy I)
      (mul_nonneg (by linarith) (normCoord_nonneg a hy o)))

/-- Sign-splitting for the lower envelope: whenever `0 ≤ lam`, `y ∈ box lb ub`,
`dotProduct a y - lam ≤ w`, and `0 ≤ w`, every inequality of `IsSoftThreshLowerEnvelope` holds
automatically. -/
theorem isSoftThreshLowerEnvelope_of_nonneg_of_sub_le {a lb ub y : ι → ℝ} {lam w : ℝ}
    (hlam : 0 ≤ lam) (hy : y ∈ box lb ub) (hw_sub : dotProduct a y - lam ≤ w) (hw0 : 0 ≤ w) :
    IsSoftThreshLowerEnvelope a lb ub lam y w :=
  isSoftThreshUpperEnvelope_of_nonpos_of_le_add hlam hy
    (by rw [neg_dotProduct]; linarith) (by linarith)

/-- Sign-split reduction of `IsSoftThreshHullPolytope`: for `0 ≤ lam`, checking
`IsSoftThreshUpperEnvelope` only when `0 < w` and `IsSoftThreshLowerEnvelope` only when `w < 0`
is necessary and sufficient. -/
theorem isSoftThreshHullPolytope_iff_sign_split {a lb ub : ι → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y : ι → ℝ) (w : ℝ) :
    IsSoftThreshHullPolytope a lb ub lam y w ↔
      y ∈ box lb ub ∧ dotProduct a y - lam ≤ w ∧ w ≤ dotProduct a y + lam ∧
        (0 < w → IsSoftThreshUpperEnvelope a lb ub lam y w) ∧
        (w < 0 → IsSoftThreshLowerEnvelope a lb ub lam y w) := by
  constructor
  · rintro ⟨hy, hu, hl⟩
    exact ⟨hy, (isSoftThreshLowerEnvelope_iff.mp hl).1, hu.1, fun _ ↦ hu, fun _ ↦ hl⟩
  · rintro ⟨hy, hsub, hadd, hpos, hneg⟩
    refine ⟨hy, ?_, ?_⟩
    · exact (lt_or_ge 0 w).elim hpos (isSoftThreshUpperEnvelope_of_nonpos_of_le_add hlam hy hadd)
    · exact (lt_or_ge w 0).elim hneg (isSoftThreshLowerEnvelope_of_nonneg_of_sub_le hlam hy hsub)

/-- Sorted-prefix separation equivalence for the soft-thresholding upper envelope: for `0 < lam`,
`y ∈ box lb ub`, and any active-sorted bijection `e : Fin (Fintype.card ι) ≃ ι`, the exponentially
many inequalities of `IsSoftThreshUpperEnvelope` hold if and only if they hold along the sorted
prefix chain `prefixFinset e r`. -/
theorem isSoftThreshUpperEnvelope_iff_prefix {a lb ub y : ι → ℝ} {lam w : ℝ} (hlam : 0 < lam)
    (hy : y ∈ box lb ub) {e : Fin (Fintype.card ι) ≃ ι} (he : IsActiveSorted a lb ub y e) :
    IsSoftThreshUpperEnvelope a lb ub lam y w ↔
      w ≤ dotProduct a y + lam ∧
      (boxMax a lb ub ≤ lam → w ≤ 0) ∧
      (∀ r ≤ Fintype.card ι, lam ≤ subsetLowerBound a lb ub (prefixFinset e r) →
        w ≤ ∑ i ∈ prefixFinset e r, a i * (y i - lowerCorner a lb ub i) +
          ((subsetLowerBound a lb ub (prefixFinset e r) - lam) /
            (subsetLowerBound a lb ub (prefixFinset e r) + lam)) *
            (∑ j ∈ (prefixFinset e r)ᶜ, a j * (y j - upperCorner a lb ub j) +
              subsetLowerBound a lb ub (prefixFinset e r) + lam)) ∧
      (∀ k : Fin (Fintype.card ι),
        lam ≤ subsetLowerBound a lb ub (prefixFinset e k.val) →
        subsetLowerBound a lb ub (prefixFinset e (k.val + 1)) < lam →
        w ≤ ∑ i ∈ prefixFinset e k.val, a i * (y i - lowerCorner a lb ub i) +
          ((subsetLowerBound a lb ub (prefixFinset e k.val) - lam) /
            (upperCorner a lb ub (e k) - lowerCorner a lb ub (e k))) *
            (y (e k) - lowerCorner a lb ub (e k))) := by
  constructor
  · intro hu
    refine ⟨hu.1, hu.2.1, fun r _ hI ↦ hu.2.2.1 (prefixFinset e r) hI, fun k hk_ge hk_lt ↦ ?_⟩
    rw [prefixFinset_succ e k] at hk_lt
    exact hu.2.2.2 (prefixFinset e k.val) (e k) (apply_notMem_prefixFinset e k) hk_ge hk_lt
  · rintro ⟨hw_add, hw_max, hw_V, hw_W⟩
    obtain ⟨w_hi, hw_le, hmem⟩ :=
      exists_ge_mem_convexHull_of_prefix hlam hy he hw_add hw_max hw_V hw_W
    exact (convexHull_graphOnBox_softThreshold_subset hlam hmem).2.1.mono_le hw_le

/-- Dual sorted-suffix separation equivalence for the soft-thresholding lower envelope along an
active-sorted bijection `e : Fin (Fintype.card ι) ≃ ι` when `0 < lam` and `y ∈ box lb ub`. -/
theorem isSoftThreshLowerEnvelope_iff_suffix {a lb ub y : ι → ℝ} {lam w : ℝ} (hlam : 0 < lam)
    (hy : y ∈ box lb ub) {e : Fin (Fintype.card ι) ≃ ι} (he : IsActiveSorted a lb ub y e) :
    IsSoftThreshLowerEnvelope a lb ub lam y w ↔
      dotProduct a y - lam ≤ w ∧
      (-lam ≤ boxMin a lb ub → 0 ≤ w) ∧
      (∀ r ≤ Fintype.card ι, subsetUpperBound a lb ub (suffixFinset e r) ≤ -lam →
        ∑ i ∈ suffixFinset e r, a i * (y i - upperCorner a lb ub i) +
          ((subsetUpperBound a lb ub (suffixFinset e r) + lam) /
            (subsetUpperBound a lb ub (suffixFinset e r) - lam)) *
            (∑ j ∈ (suffixFinset e r)ᶜ, a j * (y j - lowerCorner a lb ub j) +
              subsetUpperBound a lb ub (suffixFinset e r) - lam) ≤ w) ∧
      (∀ k : Fin (Fintype.card ι),
        subsetUpperBound a lb ub (suffixFinset e (k.val + 1)) ≤ -lam →
        -lam < subsetUpperBound a lb ub (suffixFinset e k.val) →
        ∑ i ∈ suffixFinset e (k.val + 1), a i * (y i - upperCorner a lb ub i) +
          ((subsetUpperBound a lb ub (suffixFinset e (k.val + 1)) + lam) /
            (lowerCorner a lb ub (e k) - upperCorner a lb ub (e k))) *
            (y (e k) - upperCorner a lb ub (e k)) ≤ w) := by
  constructor
  · intro hl
    obtain ⟨h1, h2, h3, h4⟩ := isSoftThreshLowerEnvelope_iff.mp hl
    refine ⟨h1, h2, fun r _ hI ↦ h3 (suffixFinset e r) hI, fun k hk_le hk_gt ↦ ?_⟩
    rw [suffixFinset_eq_insert e k] at hk_gt
    exact h4 (suffixFinset e (k.val + 1)) (e k) (apply_notMem_suffixFinset_succ e k) hk_le hk_gt
  · rintro ⟨hw_sub, hw_min, hw_U, hw_W⟩
    rw [isSoftThreshLowerEnvelope_def,
      isSoftThreshUpperEnvelope_iff_prefix hlam hy (isActiveSorted_neg_revPerm he)]
    refine ⟨by rw [neg_dotProduct]; linarith,
      fun hm ↦ by rw [boxMax_neg] at hm; linarith [hw_min (by linarith)], ?_, ?_⟩
    · intro r hr hI
      rw [prefixFinset_revPerm_eq_suffixFinset e hr] at hI ⊢
      rw [subsetLowerBound_neg_eq_neg_subsetUpperBound] at hI; rw [softSecant_neg_eq]
      linarith [hw_U (Fintype.card ι - r) (Nat.sub_le _ _) (by linarith)]
    · intro k' hk'_ge hk'_lt
      let k : Fin (Fintype.card ι) := Fin.rev k'
      have hS1 : prefixFinset (Fin.revPerm.trans e) k'.val = suffixFinset e (k.val + 1) := by
        rw [prefixFinset_revPerm_eq_suffixFinset e k'.isLt.le]
        exact congrArg (suffixFinset e) (by have := k'.isLt; simp only [k, Fin.val_rev]; omega)
      have hS0 : prefixFinset (Fin.revPerm.trans e) (k'.val + 1) = suffixFinset e k.val := by
        rw [prefixFinset_revPerm_eq_suffixFinset e k'.isLt]
        exact congrArg (suffixFinset e) (by simp only [k, Fin.val_rev])
      rw [hS1, subsetLowerBound_neg_eq_neg_subsetUpperBound] at hk'_ge
      rw [hS0, subsetLowerBound_neg_eq_neg_subsetUpperBound] at hk'_lt
      have hu_lt : subsetUpperBound a lb ub (suffixFinset e (k.val + 1)) <
          subsetUpperBound a lb ub (insert (e k) (suffixFinset e (k.val + 1))) := by
        rw [← suffixFinset_eq_insert e k]; linarith
      obtain ⟨_, hao, _, _⟩ := nondegenerate_of_subsetUpperBound_lt_insert hu_lt
      change -w ≤ ∑ i ∈ prefixFinset (Fin.revPerm.trans e) k'.val, _ + _
      rw [hS1, show (Fin.revPerm.trans e) k' = e k from rfl,
        softCross_neg_eq lam y (suffixFinset e (k.val + 1)) hao]
      linarith [hw_W k (by linarith) (by linarith)]

end BranchesAndSeparation

/-! ### Big-M mixed-integer linear formulation -/

section BigM

variable {ι : Type*} [Fintype ι]

/-- Mixed-integer big-M constraint system encoding `w = softThreshold lam (dotProduct a y)` over a
range `[mLo, mHi]` with binary indicators `ω, ζ ∈ {0, 1}`. -/
def IsSoftThreshBigM (a : ι → ℝ) (lam mLo mHi : ℝ) (y : ι → ℝ) (w ω ζ : ℝ) : Prop :=
  (ω = 0 ∨ ω = 1) ∧
  (ζ = 0 ∨ ζ = 1) ∧
  (dotProduct a y - lam ≤ w ∧ w ≤ dotProduct a y + lam) ∧
  (dotProduct a y + lam - 2 * lam * (1 - ζ) ≤ w ∧
    w ≤ dotProduct a y - lam + 2 * lam * (1 - ω)) ∧
  ((mLo + lam) * ζ ≤ w ∧ w ≤ (mHi - lam) * ω) ∧
  (lam + (mLo - lam) * (1 - ω) ≤ dotProduct a y ∧
    dotProduct a y ≤ lam + (mHi - lam) * ω) ∧
  (-lam + (mLo + lam) * ζ ≤ dotProduct a y ∧
    dotProduct a y ≤ -lam + (mHi + lam) * (1 - ζ))

/-- Definitional equality for `IsSoftThreshBigM`. -/
theorem isSoftThreshBigM_def (a : ι → ℝ) (lam mLo mHi : ℝ) (y : ι → ℝ) (w ω ζ : ℝ) :
    IsSoftThreshBigM a lam mLo mHi y w ω ζ =
      ((ω = 0 ∨ ω = 1) ∧ (ζ = 0 ∨ ζ = 1) ∧
      (dotProduct a y - lam ≤ w ∧ w ≤ dotProduct a y + lam) ∧
      (dotProduct a y + lam - 2 * lam * (1 - ζ) ≤ w ∧
        w ≤ dotProduct a y - lam + 2 * lam * (1 - ω)) ∧
      ((mLo + lam) * ζ ≤ w ∧ w ≤ (mHi - lam) * ω) ∧
      (lam + (mLo - lam) * (1 - ω) ≤ dotProduct a y ∧
        dotProduct a y ≤ lam + (mHi - lam) * ω) ∧
      (-lam + (mLo + lam) * ζ ≤ dotProduct a y ∧
        dotProduct a y ≤ -lam + (mHi + lam) * (1 - ζ))) := rfl

/-- Logical equivalence unfolding `IsSoftThreshBigM`. -/
@[simp, grind =]
theorem isSoftThreshBigM_iff {a : ι → ℝ} {lam mLo mHi : ℝ} {y : ι → ℝ} {w ω ζ : ℝ} :
    IsSoftThreshBigM a lam mLo mHi y w ω ζ ↔
      (ω = 0 ∨ ω = 1) ∧ (ζ = 0 ∨ ζ = 1) ∧
      (dotProduct a y - lam ≤ w ∧ w ≤ dotProduct a y + lam) ∧
      (dotProduct a y + lam - 2 * lam * (1 - ζ) ≤ w ∧
        w ≤ dotProduct a y - lam + 2 * lam * (1 - ω)) ∧
      ((mLo + lam) * ζ ≤ w ∧ w ≤ (mHi - lam) * ω) ∧
      (lam + (mLo - lam) * (1 - ω) ≤ dotProduct a y ∧
        dotProduct a y ≤ lam + (mHi - lam) * ω) ∧
      (-lam + (mLo + lam) * ζ ≤ dotProduct a y ∧
        dotProduct a y ≤ -lam + (mHi + lam) * (1 - ζ)) := Iff.rfl

/-- Exactness of the big-M mixed-integer formulation whenever `0 < lam` and
`mLo ≤ dotProduct a y ≤ mHi`. -/
theorem exists_isSoftThreshBigM_iff {a : ι → ℝ} {lam mLo mHi : ℝ} {y : ι → ℝ} {w : ℝ}
    (hlam : 0 < lam) (hmLo : mLo ≤ dotProduct a y) (hmHi : dotProduct a y ≤ mHi) :
    (∃ ω ζ, IsSoftThreshBigM a lam mLo mHi y w ω ζ) ↔
      w = softThreshold lam (dotProduct a y) := by
  constructor
  · rintro ⟨ω, ζ, hω, hζ, ⟨hc1, hc2⟩, ⟨hd1, hd2⟩, ⟨he1, he2⟩, ⟨hf1, hf2⟩, ⟨hg1, hg2⟩⟩
    rcases hω with rfl | rfl <;> rcases hζ with rfl | rfl
    · rw [softThreshold_of_mem_Icc (by linarith) (by linarith)]; linarith
    · rw [softThreshold_of_le_neg hlam.le (by linarith)]; linarith
    · rw [softThreshold_of_ge hlam.le (by linarith)]; linarith
    · linarith
  · rintro rfl
    by_cases hgt : lam < dotProduct a y
    · refine ⟨1, 0, Or.inr rfl, Or.inl rfl, ?_⟩
      rw [softThreshold_of_ge hlam.le hgt.le]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · by_cases hlt : dotProduct a y < -lam
      · refine ⟨0, 1, Or.inl rfl, Or.inr rfl, ?_⟩
        rw [softThreshold_of_le_neg hlam.le hlt.le]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · refine ⟨0, 0, Or.inl rfl, Or.inl rfl, ?_⟩
        rw [softThreshold_of_mem_Icc (by linarith) (by linarith)]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Box-specialized exactness of `IsSoftThreshBigM` with `mLo = boxMin a lb ub` and
`mHi = boxMax a lb ub` for `y ∈ box lb ub` and `0 < lam`. -/
theorem exists_isSoftThreshBigM_box_iff [DecidableEq ι] {a lb ub y : ι → ℝ} {lam w : ℝ}
    (hlam : 0 < lam) (hy : y ∈ box lb ub) :
    (∃ ω ζ, IsSoftThreshBigM a lam (boxMin a lb ub) (boxMax a lb ub) y w ω ζ) ↔
      w = softThreshold lam (dotProduct a y) :=
  exists_isSoftThreshBigM_iff hlam (boxMin_le_dotProduct a hy) (dotProduct_le_boxMax a hy)

end BigM

/-! ### Non-vacuity and interior-secant sharpness witnesses on `Fin 2` -/

section Witnesses

private def witA : Fin 2 → ℝ := fun _ ↦ 1

private def witLb : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -2

private def witUb : Fin 2 → ℝ := fun _ ↦ 2

private lemma wit_zero_mem_box : (0 : Fin 2 → ℝ) ∈ box witLb witUb := by
  rw [mem_box]; intro i; fin_cases i <;> norm_num [witLb, witUb]

private lemma wit_corners_eq :
    lowerCorner witA witLb witUb = witLb ∧ upperCorner witA witLb witUb = witUb := by
  constructor <;> ext i <;> fin_cases i
  · exact lowerCorner_of_nonneg witLb witUb (by norm_num [witA])
  · exact lowerCorner_of_nonneg witLb witUb (by norm_num [witA])
  · exact upperCorner_of_nonneg witLb witUb (by norm_num [witA])
  · exact upperCorner_of_nonneg witLb witUb (by norm_num [witA])

private lemma wit_subsetLowerBound_eval :
    subsetLowerBound witA witLb witUb ∅ = 4 ∧ subsetLowerBound witA witLb witUb {0} = 2 ∧
    subsetLowerBound witA witLb witUb {1} = 0 ∧
    subsetLowerBound witA witLb witUb Finset.univ = -2 := by
  obtain ⟨hlc, huc⟩ := wit_corners_eq
  have hc0 : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
  have hc1 : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [subsetLowerBound_def, Finset.compl_empty, Fin.sum_univ_two, huc]; norm_num [witA, witUb]
  · rw [subsetLowerBound_def, hc0, Finset.sum_singleton, Finset.sum_singleton, hlc, huc]
    norm_num [witA, witLb, witUb]
  · rw [subsetLowerBound_def, hc1, Finset.sum_singleton, Finset.sum_singleton, hlc, huc]
    norm_num [witA, witLb, witUb]
  · rw [subsetLowerBound_def, Finset.compl_univ, Fin.sum_univ_two, hlc]; norm_num [witA, witLb]

/-- Concrete two-variable tight convex-hull witness on `a = (1, 1)`, `lb = (0, -2)`, `ub = (2, 2)`,
`lam = 1 / 2`, and `y = (0, 0)`: `(0, 3 / 10)` belongs to
`convexHull ℝ (graphOnBox a lb ub (softThreshold (1 / 2)))` and `3 / 10` is the exact maximum
height over `y = (0, 0)` in the convex hull. -/
theorem softThresholdHull_fin2_tight_witness :
    let a : Fin 2 → ℝ := fun _ ↦ 1
    let lb : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -2
    let ub : Fin 2 → ℝ := fun _ ↦ 2
    ((0 : Fin 2 → ℝ), (3 / 10 : ℝ)) ∈
        convexHull ℝ (graphOnBox a lb ub (softThreshold (1 / 2))) ∧
      IsSoftThreshHullPolytope a lb ub (1 / 2) 0 (3 / 10) ∧
      ∀ w : ℝ, ((0 : Fin 2 → ℝ), w) ∈
        convexHull ℝ (graphOnBox a lb ub (softThreshold (1 / 2))) → w ≤ 3 / 10 := by
  change ((0 : Fin 2 → ℝ), (3 / 10 : ℝ)) ∈
        convexHull ℝ (graphOnBox witA witLb witUb (softThreshold (1 / 2))) ∧
      IsSoftThreshHullPolytope witA witLb witUb (1 / 2) 0 (3 / 10) ∧
      ∀ w : ℝ, ((0 : Fin 2 → ℝ), w) ∈
        convexHull ℝ (graphOnBox witA witLb witUb (softThreshold (1 / 2))) → w ≤ 3 / 10
  have hmem : ((0 : Fin 2 → ℝ), (3 / 10 : ℝ)) ∈
      convexHull ℝ (graphOnBox witA witLb witUb (softThreshold (1 / 2))) := by
    let y₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -1 / 2
    let y₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
    have hy₀ : y₀ ∈ box witLb witUb := by
      rw [mem_box]; intro i; fin_cases i <;> norm_num [y₀, witLb, witUb]
    have hy₁ : y₁ ∈ box witLb witUb := by
      rw [mem_box]; intro i; fin_cases i <;> norm_num [y₁, witLb, witUb]
    have hcomb : (1 - (1 / 5 : ℝ)) • y₀ + (1 / 5 : ℝ) • y₁ = 0 := by
      ext i; fin_cases i <;> simp [y₀, y₁]; norm_num
    have hd₀ : dotProduct witA y₀ = -1 / 2 := by simp [dotProduct, Fin.sum_univ_two, witA, y₀]
    have hd₁ : dotProduct witA y₁ = 2 := by simp [dotProduct, Fin.sum_univ_two, witA, y₁]
    refine mem_convexHull_graphOnBox_of_split hy₀ hy₁ (by norm_num) (by norm_num) hcomb ?_
    rw [hd₀, hd₁, softThreshold_of_mem_Icc (by norm_num) (by norm_num),
      softThreshold_of_ge (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hmem, convexHull_graphOnBox_softThreshold_subset (by norm_num) hmem, fun w hw ↦ ?_⟩
  have hpw := convexHull_graphOnBox_softThreshold_subset (by norm_num) hw
  obtain ⟨hlc, huc⟩ := wit_corners_eq
  obtain ⟨_, hl0, _, _⟩ := wit_subsetLowerBound_eval
  have hc0 : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
  have hcut := hpw.2.1.2.2.1 {0} (by linarith)
  rw [hl0, hc0, Finset.sum_singleton, Finset.sum_singleton, hlc, huc] at hcut
  norm_num [witA, witLb, witUb] at hcut; exact hcut

/-- Sharpness witness on `Fin 2` (`a = (1, 1)`, `lb = (0, -2)`, `ub = (2, 2)`, `lam = 1 / 2`,
`y = (0, 0)`, `w = 7 / 20`): `(y, w)` lies in the box, satisfies the global parallel bounds, the
global `I = ∅` secant bound, every `(I, o)` crossing cut, and the entire lower envelope
`IsSoftThreshLowerEnvelope`, yet fails `IsSoftThreshHullPolytope` (and hence lies outside
`convexHull ℝ (graphOnBox a lb ub (softThreshold (1 / 2)))`) because the interior subset inequality
at `I = {0}` evaluates to `3 / 10 < 7 / 20`. -/
theorem softThresholdHull_fin2_secant_sharpness_witness :
    let a : Fin 2 → ℝ := fun _ ↦ 1
    let lb : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -2
    let ub : Fin 2 → ℝ := fun _ ↦ 2
    let y : Fin 2 → ℝ := 0
    let w : ℝ := 7 / 20
    y ∈ box lb ub ∧
      (dotProduct a y - 1 / 2 ≤ w ∧ w ≤ dotProduct a y + 1 / 2) ∧
      w ≤ ((boxMax a lb ub - 1 / 2) / (boxMax a lb ub + 1 / 2)) * (dotProduct a y + 1 / 2) ∧
      (∀ I : Finset (Fin 2), ∀ o : Fin 2, o ∉ I →
        1 / 2 ≤ subsetLowerBound a lb ub I →
        subsetLowerBound a lb ub (insert o I) < 1 / 2 →
        w ≤ ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
          ((subsetLowerBound a lb ub I - 1 / 2) /
            (upperCorner a lb ub o - lowerCorner a lb ub o)) *
            (y o - lowerCorner a lb ub o)) ∧
      IsSoftThreshLowerEnvelope a lb ub (1 / 2) y w ∧
      ¬ IsSoftThreshHullPolytope a lb ub (1 / 2) y w ∧
      (y, w) ∉ convexHull ℝ (graphOnBox a lb ub (softThreshold (1 / 2))) := by
  change (0 : Fin 2 → ℝ) ∈ box witLb witUb ∧
    (dotProduct witA 0 - 1 / 2 ≤ 7 / 20 ∧ (7 / 20 : ℝ) ≤ dotProduct witA 0 + 1 / 2) ∧
    (7 / 20 : ℝ) ≤ ((boxMax witA witLb witUb - 1 / 2) / (boxMax witA witLb witUb + 1 / 2)) *
      (dotProduct witA 0 + 1 / 2) ∧
    (∀ I : Finset (Fin 2), ∀ o : Fin 2, o ∉ I →
      (1 / 2 : ℝ) ≤ subsetLowerBound witA witLb witUb I →
      subsetLowerBound witA witLb witUb (insert o I) < 1 / 2 →
      (7 / 20 : ℝ) ≤ ∑ i ∈ I, witA i * ((0 : Fin 2 → ℝ) i - lowerCorner witA witLb witUb i) +
        ((subsetLowerBound witA witLb witUb I - 1 / 2) /
          (upperCorner witA witLb witUb o - lowerCorner witA witLb witUb o)) *
          ((0 : Fin 2 → ℝ) o - lowerCorner witA witLb witUb o)) ∧
    IsSoftThreshLowerEnvelope witA witLb witUb (1 / 2) 0 (7 / 20) ∧
    ¬ IsSoftThreshHullPolytope witA witLb witUb (1 / 2) 0 (7 / 20) ∧
    ((0 : Fin 2 → ℝ), (7 / 20 : ℝ)) ∉
      convexHull ℝ (graphOnBox witA witLb witUb (softThreshold (1 / 2)))
  obtain ⟨hlc, huc⟩ := wit_corners_eq
  obtain ⟨hl_emp, hl0, hl1, hl_univ⟩ := wit_subsetLowerBound_eval
  have hdot : dotProduct witA (0 : Fin 2 → ℝ) = 0 := by simp [dotProduct]
  have hmax : boxMax witA witLb witUb = 4 := by rw [← subsetLowerBound_empty_eq_boxMax, hl_emp]
  have hlow : IsSoftThreshLowerEnvelope witA witLb witUb (1 / 2) 0 (7 / 20) :=
    isSoftThreshLowerEnvelope_of_nonneg_of_sub_le (by norm_num) wit_zero_mem_box
      (by rw [hdot]; norm_num) (by norm_num)
  have hnot_hull : ((0 : Fin 2 → ℝ), (7 / 20 : ℝ)) ∉
      convexHull ℝ (graphOnBox witA witLb witUb (softThreshold (1 / 2))) := fun hmem ↦ by
    have hle := softThresholdHull_fin2_tight_witness.2.2 (7 / 20) hmem; norm_num at hle
  have hnot_poly : ¬ IsSoftThreshHullPolytope witA witLb witUb (1 / 2) 0 (7 / 20) := by
    rwa [← mem_convexHull_graphOnBox_softThreshold_iff (by norm_num)]
  refine ⟨wit_zero_mem_box, ?_, ?_, ?_, hlow, hnot_poly, hnot_hull⟩
  · rw [hdot]; constructor <;> norm_num
  · rw [hmax, hdot]; norm_num
  · intro I o ho hI hIo
    have hI_cases : I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = Finset.univ := by
      by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
      · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
      · right; left; ext x; fin_cases x <;> simp [h0, h1]
      · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
      · left; ext x; fin_cases x <;> simp [h0, h1]
    have ho_cases : o = 0 ∨ o = 1 := by fin_cases o <;> simp
    rcases hI_cases with rfl | rfl | rfl | rfl
    · rcases ho_cases with rfl | rfl
      · have hins : (insert (0 : Fin 2) ∅ : Finset (Fin 2)) = {0} := by decide
        rw [hins, hl0] at hIo; norm_num at hIo
      · rw [hl_emp, hlc, huc]; norm_num [witLb, witUb]
    · rcases ho_cases with rfl | rfl
      · exact False.elim (ho (by simp))
      · rw [Finset.sum_singleton, hl0, hlc, huc]; norm_num [witA, witLb, witUb]
    · rw [hl1] at hI; norm_num at hI
    · rw [hl_univ] at hI; norm_num at hI

end Witnesses

end Optimization
