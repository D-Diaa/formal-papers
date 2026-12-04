module

public import PaperLib.Optimization.PiecewiseLinear.BoxActivation

import Mathlib.Tactic.Linarith

/-!
# Polyhedral Convex Hull of the Saturated Linear Unit over a Box

Exact polyhedral convex hull characterization, sorted-prefix separation, mixed-integer big-$M$
exactness, and sharpness witnesses for the saturated linear unit `satLin b c (dotProduct a y)` over
an axis-aligned box `box lb ub`.

## Main declarations

- **Envelope predicates and polytope**: `Optimization.IsSatLinUpperEnvelope`,
  `Optimization.isSatLinUpperEnvelope_def`, `Optimization.isSatLinUpperEnvelope_iff`,
  `Optimization.isSatLinUpperEnvelope_mono`, `Optimization.IsSatLinLowerEnvelope`,
  `Optimization.isSatLinLowerEnvelope_def`, `Optimization.isSatLinLowerEnvelope_neg`,
  `Optimization.isSatLinLowerEnvelope_iff`, `Optimization.isSatLinLowerEnvelope_mono`,
  `Optimization.IsSatLinHullPolytope`, `Optimization.isSatLinHullPolytope_def`,
  `Optimization.isSatLinHullPolytope_iff`, `Optimization.isSatLinHullPolytope_neg_iff`,
  `Optimization.convex_isSatLinUpperEnvelope`, `Optimization.convex_isSatLinLowerEnvelope`,
  `Optimization.convex_isSatLinHullPolytope`.
- **Soundness, completeness, and convex hull characterization**:
  `Optimization.isSatLinUpperEnvelope_satLin`, `Optimization.isSatLinLowerEnvelope_satLin`,
  `Optimization.graphOnBox_satLin_subset_isSatLinHullPolytope`,
  `Optimization.convexHull_graphOnBox_satLin_subset`,
  `Optimization.isSatLinHullPolytope_subset_convexHull_graphOnBox_satLin`,
  `Optimization.mem_convexHull_graphOnBox_satLin_iff`.
- **Branch simplifications and sorted-prefix separation**:
  `Optimization.isSatLinHullPolytope_iff_eq_left_of_boxMax_le`,
  `Optimization.isSatLinHullPolytope_iff_eq_right_of_le_boxMin`,
  `Optimization.isSatLinHullPolytope_iff_eq_dotProduct_of_box_subset`,
  `Optimization.isSatLinUpperEnvelope_iff_prefix`,
  `Optimization.isSatLinLowerEnvelope_iff_suffix`.
- **Big-$M$ formulation**: `Optimization.IsSatLinBigM`, `Optimization.isSatLinBigM_def`,
  `Optimization.isSatLinBigM_iff`, `Optimization.exists_isSatLinBigM_iff`.
- **Non-vacuity and sharpness witnesses**: `Optimization.satLin_twoDim_midpoint_mem_convexHull`,
  `Optimization.satLin_twoDim_cut_separation_witness`, `Optimization.satLin_twoDim_bigM_witness`.
-/

@[expose] public section

namespace Optimization

/-! ### Upper and lower envelopes and the saturated-linear hull polytope -/

section EnvelopeDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Upper-envelope inequalities for the convex hull of `w = satLin b c (dotProduct a y)` over
`box lb ub`. -/
def IsSatLinUpperEnvelope (a lb ub : ι → ℝ) (b c : ℝ) (y : ι → ℝ) (w : ℝ) : Prop :=
  w ≤ c ∧
  (boxMax a lb ub ≤ b → w ≤ b) ∧
  (b ≤ boxMin a lb ub → w ≤ dotProduct a y) ∧
  (∀ I : Finset ι, subsetLowerBound a lb ub I < b →
    w ≤ b + ((c - b) / (c - subsetLowerBound a lb ub I)) *
      ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i)) ∧
  (∀ I : Finset ι, ∀ o : ι, o ∉ I → b ≤ subsetLowerBound a lb ub I →
    subsetLowerBound a lb ub (insert o I) < b →
    w ≤ b + ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
      ((subsetLowerBound a lb ub I - b) / (upperCorner a lb ub o - lowerCorner a lb ub o)) *
        (y o - lowerCorner a lb ub o))

/-- Definitional equality for `IsSatLinUpperEnvelope`. -/
theorem isSatLinUpperEnvelope_def (a lb ub : ι → ℝ) (b c : ℝ) (y : ι → ℝ) (w : ℝ) :
    IsSatLinUpperEnvelope a lb ub b c y w =
      (w ≤ c ∧
      (boxMax a lb ub ≤ b → w ≤ b) ∧
      (b ≤ boxMin a lb ub → w ≤ dotProduct a y) ∧
      (∀ I : Finset ι, subsetLowerBound a lb ub I < b →
        w ≤ b + ((c - b) / (c - subsetLowerBound a lb ub I)) *
          ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i)) ∧
      (∀ I : Finset ι, ∀ o : ι, o ∉ I → b ≤ subsetLowerBound a lb ub I →
        subsetLowerBound a lb ub (insert o I) < b →
        w ≤ b + ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
          ((subsetLowerBound a lb ub I - b) /
            (upperCorner a lb ub o - lowerCorner a lb ub o)) *
            (y o - lowerCorner a lb ub o))) := rfl

/-- Logical equivalence unfolding `IsSatLinUpperEnvelope`. -/
theorem isSatLinUpperEnvelope_iff (a lb ub : ι → ℝ) (b c : ℝ) (y : ι → ℝ) (w : ℝ) :
    IsSatLinUpperEnvelope a lb ub b c y w ↔
      w ≤ c ∧
      (boxMax a lb ub ≤ b → w ≤ b) ∧
      (b ≤ boxMin a lb ub → w ≤ dotProduct a y) ∧
      (∀ I : Finset ι, subsetLowerBound a lb ub I < b →
        w ≤ b + ((c - b) / (c - subsetLowerBound a lb ub I)) *
          ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i)) ∧
      (∀ I : Finset ι, ∀ o : ι, o ∉ I → b ≤ subsetLowerBound a lb ub I →
        subsetLowerBound a lb ub (insert o I) < b →
        w ≤ b + ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
          ((subsetLowerBound a lb ub I - b) /
            (upperCorner a lb ub o - lowerCorner a lb ub o)) *
            (y o - lowerCorner a lb ub o)) := Iff.rfl

/-- Downward monotonicity of `IsSatLinUpperEnvelope` in the output coordinate `w`. -/
theorem isSatLinUpperEnvelope_mono {a lb ub : ι → ℝ} {b c : ℝ} {y : ι → ℝ} {w₁ w₂ : ℝ}
    (hw : IsSatLinUpperEnvelope a lb ub b c y w₂) (hle : w₁ ≤ w₂) :
    IsSatLinUpperEnvelope a lb ub b c y w₁ := by
  rcases (isSatLinUpperEnvelope_iff a lb ub b c y w₂).mp hw with ⟨h1, h2, h3, h4, h5⟩
  exact (isSatLinUpperEnvelope_iff a lb ub b c y w₁).mpr
    ⟨hle.trans h1, fun h ↦ hle.trans (h2 h), fun h ↦ hle.trans (h3 h),
      fun I hI ↦ hle.trans (h4 I hI), fun I o ho h1' h2' ↦ hle.trans (h5 I o ho h1' h2')⟩

/-- Lower-envelope inequalities for the convex hull of `w = satLin b c (dotProduct a y)` over
`box lb ub`, defined by sign duality from `IsSatLinUpperEnvelope`. -/
def IsSatLinLowerEnvelope (a lb ub : ι → ℝ) (b c : ℝ) (y : ι → ℝ) (w : ℝ) : Prop :=
  IsSatLinUpperEnvelope (-a) lb ub (-c) (-b) y (-w)

/-- Definitional equality for `IsSatLinLowerEnvelope`. -/
theorem isSatLinLowerEnvelope_def (a lb ub : ι → ℝ) (b c : ℝ) (y : ι → ℝ) (w : ℝ) :
    IsSatLinLowerEnvelope a lb ub b c y w =
      IsSatLinUpperEnvelope (-a) lb ub (-c) (-b) y (-w) := rfl

/-- Sign-reflection identity relating `IsSatLinLowerEnvelope` and `IsSatLinUpperEnvelope`. -/
theorem isSatLinLowerEnvelope_neg (a lb ub : ι → ℝ) (b c : ℝ) (y : ι → ℝ) (w : ℝ) :
    IsSatLinLowerEnvelope (-a) lb ub (-c) (-b) y (-w) ↔
      IsSatLinUpperEnvelope a lb ub b c y w := by
  rw [isSatLinLowerEnvelope_def, neg_neg, neg_neg, neg_neg, neg_neg]

private lemma satlin_chord_neg_le_iff (a lb ub y : ι → ℝ) (b c w : ℝ) (I : Finset ι) :
    (-w ≤ -c + ((-b - -c) / (-b - subsetLowerBound (-a) lb ub I)) *
      ∑ i ∈ I, (-a) i * (y i - lowerCorner (-a) lb ub i)) ↔
      c + ((b - c) / (b - subsetUpperBound a lb ub I)) *
        ∑ i ∈ I, a i * (y i - upperCorner a lb ub i) ≤ w := by
  rw [subsetLowerBound_neg_eq_neg_subsetUpperBound]
  simp_rw [neg_mul_sub_lowerCorner_neg, Finset.sum_neg_distrib]
  have hfrac : (-b - -c) / (-b - -subsetUpperBound a lb ub I) =
      (b - c) / (b - subsetUpperBound a lb ub I) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hfrac, mul_neg]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma satlin_cut_neg_le_iff {a lb ub y : ι → ℝ} {c w : ℝ} {I : Finset ι} {o : ι}
    (ha : a o ≠ 0) :
    (-w ≤ -c + ∑ i ∈ I, (-a) i * (y i - lowerCorner (-a) lb ub i) +
      ((subsetLowerBound (-a) lb ub I - -c) /
        (upperCorner (-a) lb ub o - lowerCorner (-a) lb ub o)) *
        (y o - lowerCorner (-a) lb ub o)) ↔
      c + ∑ i ∈ I, a i * (y i - upperCorner a lb ub i) +
        ((subsetUpperBound a lb ub I - c) /
          (lowerCorner a lb ub o - upperCorner a lb ub o)) *
          (y o - upperCorner a lb ub o) ≤ w := by
  rw [subsetLowerBound_neg_eq_neg_subsetUpperBound,
    upperCorner_neg_of_ne_zero _ _ ha, lowerCorner_neg_of_ne_zero _ _ ha]
  simp_rw [neg_mul_sub_lowerCorner_neg, Finset.sum_neg_distrib]
  have hfrac : (-subsetUpperBound a lb ub I - -c) /
      (lowerCorner a lb ub o - upperCorner a lb ub o) =
      -((subsetUpperBound a lb ub I - c) /
        (lowerCorner a lb ub o - upperCorner a lb ub o)) := by
    rw [← neg_div]; ring_nf
  rw [hfrac]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Explicit characterization of `IsSatLinLowerEnvelope` in terms of `subsetUpperBound`,
`upperCorner`, `lowerCorner`, `boxMax`, and `boxMin`. -/
theorem isSatLinLowerEnvelope_iff (a lb ub : ι → ℝ) (b c : ℝ) (y : ι → ℝ) (w : ℝ) :
    IsSatLinLowerEnvelope a lb ub b c y w ↔
      b ≤ w ∧
      (c ≤ boxMin a lb ub → c ≤ w) ∧
      (boxMax a lb ub ≤ c → dotProduct a y ≤ w) ∧
      (∀ I : Finset ι, c < subsetUpperBound a lb ub I →
        c + ((b - c) / (b - subsetUpperBound a lb ub I)) *
          ∑ i ∈ I, a i * (y i - upperCorner a lb ub i) ≤ w) ∧
      (∀ I : Finset ι, ∀ o : ι, o ∉ I → subsetUpperBound a lb ub I ≤ c →
        c < subsetUpperBound a lb ub (insert o I) →
        c + ∑ i ∈ I, a i * (y i - upperCorner a lb ub i) +
          ((subsetUpperBound a lb ub I - c) /
            (lowerCorner a lb ub o - upperCorner a lb ub o)) *
            (y o - upperCorner a lb ub o) ≤ w) := by
  rw [isSatLinLowerEnvelope_def, isSatLinUpperEnvelope_iff]
  have hmax : boxMax (-a) lb ub ≤ -c ↔ c ≤ boxMin a lb ub := by
    rw [boxMax_neg]; exact neg_le_neg_iff
  have hmin : -c ≤ boxMin (-a) lb ub ↔ boxMax a lb ub ≤ c := by
    rw [boxMin_neg]; exact neg_le_neg_iff
  refine and_congr (by constructor <;> intro h <;> linarith) (and_congr ?_ (and_congr ?_
    (and_congr ?_ ?_)))
  · rw [hmax]; exact ⟨fun h h1 ↦ by linarith [h h1], fun h h1 ↦ by linarith [h h1]⟩
  · rw [hmin, neg_dotProduct]; exact ⟨fun h h1 ↦ by linarith [h h1], fun h h1 ↦ by linarith [h h1]⟩
  · refine forall_congr' fun I ↦ ?_
    have hlt_iff : subsetLowerBound (-a) lb ub I < -c ↔ c < subsetUpperBound a lb ub I := by
      rw [subsetLowerBound_neg_eq_neg_subsetUpperBound]; exact neg_lt_neg_iff
    rw [hlt_iff, satlin_chord_neg_le_iff a lb ub y b c w I]
  · refine forall₂_congr fun I o ↦ ?_
    have h1_iff : -c ≤ subsetLowerBound (-a) lb ub I ↔ subsetUpperBound a lb ub I ≤ c := by
      rw [subsetLowerBound_neg_eq_neg_subsetUpperBound]; exact neg_le_neg_iff
    have h2_iff : subsetLowerBound (-a) lb ub (insert o I) < -c ↔
        c < subsetUpperBound a lb ub (insert o I) := by
      rw [subsetLowerBound_neg_eq_neg_subsetUpperBound]; exact neg_lt_neg_iff
    constructor
    · intro h ho h1 h2
      obtain ⟨_, ha, _, _⟩ := nondegenerate_of_subsetUpperBound_lt_insert (by linarith :
        subsetUpperBound a lb ub I < subsetUpperBound a lb ub (insert o I))
      exact (satlin_cut_neg_le_iff ha).mp (h ho (h1_iff.mpr h1) (h2_iff.mpr h2))
    · intro h ho h1 h2
      obtain ⟨_, ha, _, _⟩ := nondegenerate_of_subsetUpperBound_lt_insert (by
        have := h1_iff.mp h1; have := h2_iff.mp h2; linarith :
        subsetUpperBound a lb ub I < subsetUpperBound a lb ub (insert o I))
      exact (satlin_cut_neg_le_iff ha).mpr (h ho (h1_iff.mp h1) (h2_iff.mp h2))

/-- Upward monotonicity of `IsSatLinLowerEnvelope` in the output coordinate `w`. -/
theorem isSatLinLowerEnvelope_mono {a lb ub : ι → ℝ} {b c : ℝ} {y : ι → ℝ} {w₁ w₂ : ℝ}
    (hw : IsSatLinLowerEnvelope a lb ub b c y w₁) (hle : w₁ ≤ w₂) :
    IsSatLinLowerEnvelope a lb ub b c y w₂ :=
  isSatLinUpperEnvelope_mono hw (neg_le_neg hle)

/-- Polyhedral convex-hull candidate polytope for `satLin b c (dotProduct a y)` over `box lb ub`. -/
def IsSatLinHullPolytope (a lb ub : ι → ℝ) (b c : ℝ) (y : ι → ℝ) (w : ℝ) : Prop :=
  y ∈ box lb ub ∧ IsSatLinUpperEnvelope a lb ub b c y w ∧ IsSatLinLowerEnvelope a lb ub b c y w

/-- Definitional equality for `IsSatLinHullPolytope`. -/
theorem isSatLinHullPolytope_def (a lb ub : ι → ℝ) (b c : ℝ) (y : ι → ℝ) (w : ℝ) :
    IsSatLinHullPolytope a lb ub b c y w =
      (y ∈ box lb ub ∧ IsSatLinUpperEnvelope a lb ub b c y w ∧
        IsSatLinLowerEnvelope a lb ub b c y w) := rfl

/-- Logical equivalence unfolding `IsSatLinHullPolytope`. -/
@[simp, grind =]
theorem isSatLinHullPolytope_iff (a lb ub : ι → ℝ) (b c : ℝ) (y : ι → ℝ) (w : ℝ) :
    IsSatLinHullPolytope a lb ub b c y w ↔
      y ∈ box lb ub ∧ IsSatLinUpperEnvelope a lb ub b c y w ∧
        IsSatLinLowerEnvelope a lb ub b c y w := Iff.rfl

/-- Sign-reflection invariance of `IsSatLinHullPolytope`. -/
theorem isSatLinHullPolytope_neg_iff (a lb ub : ι → ℝ) (b c : ℝ) (y : ι → ℝ) (w : ℝ) :
    IsSatLinHullPolytope (-a) lb ub (-c) (-b) y (-w) ↔
      IsSatLinHullPolytope a lb ub b c y w := by
  simp only [isSatLinHullPolytope_iff, isSatLinLowerEnvelope_neg]
  exact ⟨fun ⟨hy, h1, h2⟩ ↦ ⟨hy, h2, h1⟩, fun ⟨hy, h1, h2⟩ ↦ ⟨hy, h2, h1⟩⟩

private lemma convex_sub_const {s t : ℝ} (hst : s + t = 1) (x₁ x₂ c₀ : ℝ) :
    s * x₁ + t * x₂ - c₀ = s * (x₁ - c₀) + t * (x₂ - c₀) := by
  calc s * x₁ + t * x₂ - c₀ = s * x₁ + t * x₂ - (s + t) * c₀ := by rw [hst, one_mul]
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
private lemma convex_sum_sub_lower (a lb ub : ι → ℝ) {s t : ℝ} (hst : s + t = 1)
    (y₁ y₂ : ι → ℝ) (I : Finset ι) :
    ∑ i ∈ I, a i * ((s • y₁ + t • y₂) i - lowerCorner a lb ub i) =
      s * (∑ i ∈ I, a i * (y₁ i - lowerCorner a lb ub i)) +
        t * (∑ i ∈ I, a i * (y₂ i - lowerCorner a lb ub i)) := by
  simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [convex_sub_const hst]; ring

/-- Convexity of the upper-envelope halfspace intersection in `(y, w)`. -/
theorem convex_isSatLinUpperEnvelope (a lb ub : ι → ℝ) (b c : ℝ) :
    Convex ℝ {p : (ι → ℝ) × ℝ | IsSatLinUpperEnvelope a lb ub b c p.1 p.2} := by
  intro p hp q hq s t hs ht hst
  rcases (isSatLinUpperEnvelope_iff a lb ub b c p.1 p.2).mp hp with ⟨hp1, hp2, hp3, hp4, hp5⟩
  rcases (isSatLinUpperEnvelope_iff a lb ub b c q.1 q.2).mp hq with ⟨hq1, hq2, hq3, hq4, hq5⟩
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  rw [isSatLinUpperEnvelope_iff]
  refine ⟨?_, fun hmax ↦ ?_, fun hmin ↦ ?_, fun I hI ↦ ?_, fun I o ho h1 h2 ↦ ?_⟩
  · calc s * p.2 + t * q.2 ≤ s * c + t * c :=
          add_le_add (mul_le_mul_of_nonneg_left hp1 hs) (mul_le_mul_of_nonneg_left hq1 ht)
      _ = c := by rw [← add_mul, hst, one_mul]
  · exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (hp2 hmax) hs)
      (mul_le_mul_of_nonneg_left (hq2 hmax) ht)) (by rw [← add_mul, hst, one_mul])
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hp3 hmin) hs)
      (mul_le_mul_of_nonneg_left (hq3 hmin) ht)
  · rw [convex_sum_sub_lower a lb ub hst]
    have h4 := add_le_add (mul_le_mul_of_nonneg_left (hp4 I hI) hs)
      (mul_le_mul_of_nonneg_left (hq4 I hI) ht)
    have hid : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
    linarith
  · have hlin := convex_sum_sub_lower a lb ub hst p.1 q.1 I
    have ho_eq : (s • p.1 + t • q.1) o - lowerCorner a lb ub o =
        s * (p.1 o - lowerCorner a lb ub o) + t * (q.1 o - lowerCorner a lb ub o) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact convex_sub_const hst _ _ _
    have h5 := add_le_add (mul_le_mul_of_nonneg_left (hp5 I o ho h1 h2) hs)
      (mul_le_mul_of_nonneg_left (hq5 I o ho h1 h2) ht)
    have hid : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
    rw [hlin, ho_eq]; linarith

/-- Convexity of the lower-envelope halfspace intersection in `(y, w)`. -/
theorem convex_isSatLinLowerEnvelope (a lb ub : ι → ℝ) (b c : ℝ) :
    Convex ℝ {p : (ι → ℝ) × ℝ | IsSatLinLowerEnvelope a lb ub b c p.1 p.2} := by
  intro p hp q hq s t hs ht hst
  have hconv := convex_isSatLinUpperEnvelope (-a) lb ub (-c) (-b)
    (show (p.1, -p.2) ∈ {q | IsSatLinUpperEnvelope (-a) lb ub (-c) (-b) q.1 q.2} from hp)
    (show (q.1, -q.2) ∈ {q | IsSatLinUpperEnvelope (-a) lb ub (-c) (-b) q.1 q.2} from hq)
    hs ht hst
  have hw : -(s * p.2 + t * q.2) = s * -p.2 + t * -q.2 := by ring
  simpa only [isSatLinLowerEnvelope_def, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hw] using hconv

/-- Convexity of the polyhedral hull candidate set `{p | IsSatLinHullPolytope a lb ub b c p.1 p.2}`.
-/
theorem convex_isSatLinHullPolytope (a lb ub : ι → ℝ) (b c : ℝ) :
    Convex ℝ {p : (ι → ℝ) × ℝ | IsSatLinHullPolytope a lb ub b c p.1 p.2} := by
  have hbox : Convex ℝ {p : (ι → ℝ) × ℝ | p.1 ∈ box lb ub} := fun _ hp _ hq _ _ hs ht hst ↦
    convex_box lb ub hp hq hs ht hst
  have hset : {p : (ι → ℝ) × ℝ | IsSatLinHullPolytope a lb ub b c p.1 p.2} =
      {p : (ι → ℝ) × ℝ | p.1 ∈ box lb ub} ∩
        ({p : (ι → ℝ) × ℝ | IsSatLinUpperEnvelope a lb ub b c p.1 p.2} ∩
          {p : (ι → ℝ) × ℝ | IsSatLinLowerEnvelope a lb ub b c p.1 p.2}) := by
    ext p; simp [isSatLinHullPolytope_iff]
  rw [hset]
  exact hbox.inter ((convex_isSatLinUpperEnvelope a lb ub b c).inter
    (convex_isSatLinLowerEnvelope a lb ub b c))

end EnvelopeDefs

/-! ### Soundness on the graph and its convex hull -/

section Soundness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Soundness of the upper-envelope inequalities on `graphOnBox a lb ub (satLin b c)`. -/
theorem isSatLinUpperEnvelope_satLin {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub)
    {b c : ℝ} (hbc : b < c) :
    IsSatLinUpperEnvelope a lb ub b c y (satLin b c (dotProduct a y)) := by
  rw [isSatLinUpperEnvelope_iff]
  refine ⟨satLin_le_right b c _, fun hmax ↦ ?_, fun hmin ↦ ?_, fun I hI ↦ ?_,
    fun I o ho h1 h2 ↦ ?_⟩
  · rw [satLin_of_le_left hbc.le ((dotProduct_le_boxMax a hy).trans hmax)]
  · rw [satLin_def, max_eq_left (hmin.trans (boxMin_le_dotProduct a hy))]
    exact min_le_left _ _
  · set A := ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i)
    set B := subsetLowerBound a lb ub I + ∑ j ∈ Iᶜ, a j * (y j - upperCorner a lb ub j)
    have hdot : dotProduct a y = A + B := by
      rw [dotProduct_eq_subsetLowerBound_add a lb ub y I]; ring
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ mul_sub_lowerCorner_nonneg a hy i
    have hB : B ≤ subsetLowerBound a lb ub I := by
      linarith [Finset.sum_nonpos (s := Iᶜ) fun j _ ↦ mul_sub_upperCorner_nonpos a hy j]
    have hcb : 0 < c - b := sub_pos.mpr hbc
    have hcl : 0 < c - subsetLowerBound a lb ub I := by linarith
    set U := b + ((c - b) / (c - subsetLowerBound a lb ub I)) * A
    have hUb : b ≤ U := by
      have hnn := mul_nonneg (div_nonneg hcb.le hcl.le) hA; linarith
    have hUc_of : c - subsetLowerBound a lb ub I ≤ A → c ≤ U := fun hAge ↦ by
      have hne : c - subsetLowerBound a lb ub I ≠ 0 := hcl.ne'
      have hmul : c - b ≤ ((c - b) / (c - subsetLowerBound a lb ub I)) * A := by
        calc c - b = ((c - b) / (c - subsetLowerBound a lb ub I)) *
              (c - subsetLowerBound a lb ub I) := by field_simp [hne]
          _ ≤ _ := mul_le_mul_of_nonneg_left hAge (div_nonneg hcb.le hcl.le)
      linarith
    rw [hdot]
    rcases le_total (A + B) b with hle | hle
    · rwa [satLin_of_le_left hbc.le hle]
    · rcases le_total c (A + B) with hge | hge
      · rw [satLin_of_right_le hge]; exact hUc_of (by linarith)
      · rw [satLin_of_mem_Icc hle hge]
        rcases le_total (c - subsetLowerBound a lb ub I) A with hAge | hAle
        · exact hge.trans (hUc_of hAge)
        · have h2' : (c - subsetLowerBound a lb ub I) *
              (U - (A + subsetLowerBound a lb ub I)) =
              (b - subsetLowerBound a lb ub I) * (c - subsetLowerBound a lb ub I - A) := by
            have hne : c - subsetLowerBound a lb ub I ≠ 0 := hcl.ne'
            dsimp only [U]; field_simp [hne]; ring
          have hprod := mul_nonneg (by linarith : 0 ≤ b - subsetLowerBound a lb ub I)
            (by linarith : 0 ≤ c - subsetLowerBound a lb ub I - A)
          linarith [nonneg_of_mul_nonneg_right (by nlinarith :
            0 ≤ (c - subsetLowerBound a lb ub I) * (U - (A + B))) hcl]
  · obtain ⟨_, _, _, hne⟩ := nondegenerate_of_subsetLowerBound_insert_lt (by linarith :
      subsetLowerBound a lb ub (insert o I) < subsetLowerBound a lb ub I)
    rw [div_upperCorner_sub_lowerCorner_mul_eq a lb ub y hne]
    set R := b + ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
      (subsetLowerBound a lb ub I - b) * normCoord a lb ub y o
    have hRb : b ≤ R := by
      have h1' := Finset.sum_nonneg fun i (_ : i ∈ I) ↦ mul_sub_lowerCorner_nonneg a hy i
      have h2' := mul_nonneg (sub_nonneg.mpr h1) (normCoord_nonneg a hy o)
      dsimp only [R]; linarith
    rcases le_total (dotProduct a y) b with hle | hge
    · rwa [satLin_of_le_left hbc.le hle]
    · have hsat : satLin b c (dotProduct a y) ≤ dotProduct a y := by
        rw [satLin_def, max_eq_left hge]; exact min_le_left _ _
      have hcompl : ∑ j ∈ Iᶜ, a j * (y j - upperCorner a lb ub j) ≤
          a o * (y o - upperCorner a lb ub o) := by
        have hnp := Finset.sum_nonpos (s := Iᶜ.erase o) fun j _ ↦ mul_sub_upperCorner_nonpos a hy j
        rw [← Finset.sum_erase_add _ _ (Finset.mem_compl.mpr ho)]; linarith
      have hco : subsetLowerBound a lb ub I - b < |a o| * (ub o - lb o) := by
        rw [← subsetLowerBound_sub_insert_eq_abs a lb ub ho]; linarith
      have hdot := dotProduct_eq_subsetLowerBound_add a lb ub y I
      have ho_id := mul_sub_upperCorner_eq_neg_abs_mul_one_sub_normCoord a hy o
      have hgap := mul_nonneg (by linarith : 0 ≤ |a o| * (ub o - lb o) -
        (subsetLowerBound a lb ub I - b)) (sub_nonneg.mpr (normCoord_le_one a hy o))
      exact hsat.trans (by dsimp only [R]; linarith)

/-- Soundness of the lower-envelope inequalities on `graphOnBox a lb ub (satLin b c)`. -/
theorem isSatLinLowerEnvelope_satLin {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub)
    {b c : ℝ} (hbc : b < c) :
    IsSatLinLowerEnvelope a lb ub b c y (satLin b c (dotProduct a y)) := by
  rw [isSatLinLowerEnvelope_def, ← satLin_neg hbc.le, ← neg_dotProduct]
  exact isSatLinUpperEnvelope_satLin hy (by linarith)

/-- Every point on `graphOnBox a lb ub (satLin b c)` satisfies `IsSatLinHullPolytope`. -/
theorem graphOnBox_satLin_subset_isSatLinHullPolytope (a lb ub : ι → ℝ) {b c : ℝ} (hbc : b < c) :
    graphOnBox a lb ub (satLin b c) ⊆
      {p : (ι → ℝ) × ℝ | IsSatLinHullPolytope a lb ub b c p.1 p.2} := by
  rintro ⟨y, w⟩ ⟨hy, hw⟩
  dsimp only at hy hw
  rw [hw]
  exact ⟨hy, isSatLinUpperEnvelope_satLin hy hbc, isSatLinLowerEnvelope_satLin hy hbc⟩

/-- Soundness: `convexHull ℝ (graphOnBox a lb ub (satLin b c))` is contained in the polytope
defined by `IsSatLinHullPolytope`. -/
theorem convexHull_graphOnBox_satLin_subset (a lb ub : ι → ℝ) {b c : ℝ} (hbc : b < c) :
    convexHull ℝ (graphOnBox a lb ub (satLin b c)) ⊆
      {p : (ι → ℝ) × ℝ | IsSatLinHullPolytope a lb ub b c p.1 p.2} :=
  convexHull_min (graphOnBox_satLin_subset_isSatLinHullPolytope a lb ub hbc)
    (convex_isSatLinHullPolytope a lb ub b c)

end Soundness

/-! ### Completeness via sorted-prefix two-point splitting -/

section Completeness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def satLinChordU (a lb ub y : ι → ℝ) (b c : ℝ) (I : Finset ι) : ℝ :=
  b + ((c - b) / (c - subsetLowerBound a lb ub I)) *
    ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i)

private noncomputable def satLinCutW (a lb ub y : ι → ℝ) (b : ℝ) (I : Finset ι) (o : ι) : ℝ :=
  b + ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
    (subsetLowerBound a lb ub I - b) * normCoord a lb ub y o

private lemma mem_convexHull_of_eq_c {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub)
    {b c : ℝ} (hbc : b < c) (hmin : boxMin a lb ub < b)
    (hcU : c ≤ satLinChordU a lb ub y b c Finset.univ) :
    (y, c) ∈ convexHull ℝ (graphOnBox a lb ub (satLin b c)) := by
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hcm : 0 < c - boxMin a lb ub := by linarith
  have hsum_eq : ∑ i : ι, a i * (y i - lowerCorner a lb ub i) =
      dotProduct a y - boxMin a lb ub := by rw [dotProduct_eq_boxMin_add a lb ub y]; ring
  dsimp only [satLinChordU] at hcU; rw [subsetLowerBound_univ, hsum_eq] at hcU
  have h1 : c - b ≤ ((c - b) / (c - boxMin a lb ub)) * (dotProduct a y - boxMin a lb ub) := by
    linarith
  have hmul : (c - b) * (c - boxMin a lb ub) ≤ (c - b) * (dotProduct a y - boxMin a lb ub) := by
    have hne : c - boxMin a lb ub ≠ 0 := hcm.ne'
    calc (c - b) * (c - boxMin a lb ub)
        ≤ (((c - b) / (c - boxMin a lb ub)) * (dotProduct a y - boxMin a lb ub)) *
            (c - boxMin a lb ub) := mul_le_mul_of_nonneg_right h1 hcm.le
      _ = _ := by field_simp [hne]
  exact subset_convexHull ℝ _ ⟨hy, (satLin_of_right_le
    (by linarith [le_of_mul_le_mul_left hmul hcb])).symm⟩

private lemma mem_convexHull_of_zero_prefix {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub)
    {b c : ℝ} (hbc : b < c) {I : Finset ι} (hIl : subsetLowerBound a lb ub I < b)
    (hA0 : ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) = 0) :
    (y, b) ∈ convexHull ℝ (graphOnBox a lb ub (satLin b c)) := by
  have hdot : dotProduct a y ≤ subsetLowerBound a lb ub I := by
    rw [dotProduct_eq_subsetLowerBound_add a lb ub y I, hA0, add_zero]
    linarith [Finset.sum_nonpos (s := Iᶜ) fun j _ ↦ mul_sub_upperCorner_nonpos a hy j]
  exact subset_convexHull ℝ _ ⟨hy, (satLin_of_le_left hbc.le (hdot.trans hIl.le)).symm⟩

private lemma mem_convexHull_of_eq_Wk {n k : ℕ} (hkn : k < n) (e : Fin n ≃ ι)
    {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (hs : IsActiveSorted a lb ub y e)
    {b c : ℝ} (hbc : b < c)
    (hk_ge : b ≤ subsetLowerBound a lb ub (prefixFinset e k))
    (hk_lt : subsetLowerBound a lb ub (prefixFinset e (k + 1)) < b)
    (hWk_c : satLinCutW a lb ub y b (prefixFinset e k) (e ⟨k, hkn⟩) ≤ c)
    (hWk_U : satLinCutW a lb ub y b (prefixFinset e k) (e ⟨k, hkn⟩) ≤
      satLinChordU a lb ub y b c (prefixFinset e (k + 1))) :
    (y, satLinCutW a lb ub y b (prefixFinset e k) (e ⟨k, hkn⟩)) ∈
      convexHull ℝ (graphOnBox a lb ub (satLin b c)) := by
  set S := prefixFinset e; set kFin : Fin n := ⟨k, hkn⟩; set o := e kFin
  have hSk1 : S (k + 1) = insert o (S k) := prefixFinset_succ e kFin
  have ho_not : o ∉ S k := apply_notMem_prefixFinset e kFin
  obtain ⟨_, hao, _, hneo⟩ := nondegenerate_of_subsetLowerBound_insert_lt (by
    rw [← hSk1]; exact hk_lt.trans_le hk_ge :
    subsetLowerBound a lb ub (insert o (S k)) < subsetLowerBound a lb ub (S k))
  set μ := normCoord a lb ub y o
  have hst : sortedThreshold a lb ub y e (kFin.val + 1) = μ :=
    sortedThreshold_succ_of_active a lb ub y e kFin hao hneo
  have hI_k1 : ∀ i ∈ S (k + 1), a i ≠ 0 → upperCorner a lb ub i ≠ lowerCorner a lb ub i →
      normCoord a lb ub y i ≤ μ := fun i hi hai hnei ↦
    hst ▸ normCoord_le_sortedThreshold_of_mem hy hs hi hai hnei
  have hI_k : ∀ i ∈ S k, a i ≠ 0 → upperCorner a lb ub i ≠ lowerCorner a lb ub i →
      normCoord a lb ub y i ≤ μ := fun i hi ↦ hI_k1 i (prefixFinset_mono e (Nat.le_succ k) hi)
  have hIc_k : ∀ j ∈ (S k)ᶜ, a j ≠ 0 → upperCorner a lb ub j ≠ lowerCorner a lb ub j →
      μ ≤ normCoord a lb ub y j := fun j hj haj hnej ↦
    hst ▸ sortedThreshold_succ_le_normCoord_of_notMem hy hs (Finset.mem_compl.mp hj) haj hnej
  rcases eq_or_lt_of_le (normCoord_nonneg a hy o) with hμ_zero | hμ_pos
  · have hzero : ∀ i ∈ S (k + 1), a i * (y i - lowerCorner a lb ub i) = 0 := fun i hi ↦ by
      rw [mul_sub_lowerCorner_eq_abs_mul_normCoord a hy i]
      by_cases hai : a i = 0
      · simp [hai]
      · by_cases hnei : upperCorner a lb ub i = lowerCorner a lb ub i
        · rw [(upperCorner_eq_lowerCorner_iff a lb ub i).mp hnei]; simp
        · rw [le_antisymm ((hI_k1 i hi hai hnei).trans hμ_zero.symm.le)
            (normCoord_nonneg a hy i), mul_zero]
    have hsum0 := Finset.sum_eq_zero fun i hi ↦ hzero i (prefixFinset_mono e (Nat.le_succ k) hi)
    rw [show satLinCutW a lb ub y b (S k) o = b by
      dsimp only [satLinCutW]; rw [hsum0, ← hμ_zero]; ring]
    exact mem_convexHull_of_zero_prefix hy hbc hk_lt (Finset.sum_eq_zero hzero)
  · rcases eq_or_lt_of_le (normCoord_le_one a hy o) with hμ_one | hμ_lt1
    · have hzero_c : ∀ j ∈ (S k)ᶜ, a j * (y j - upperCorner a lb ub j) = 0 := fun j hj ↦ by
        rw [mul_sub_upperCorner_eq_neg_abs_mul_one_sub_normCoord a hy j]
        by_cases haj : a j = 0
        · simp [haj]
        · by_cases hnej : upperCorner a lb ub j = lowerCorner a lb ub j
          · rw [(upperCorner_eq_lowerCorner_iff a lb ub j).mp hnej]; simp
          · rw [le_antisymm (normCoord_le_one a hy j) (hμ_one.symm.le.trans (hIc_k j hj haj hnej)),
              sub_self, mul_zero, neg_zero]
      have hdot_eq : dotProduct a y = satLinCutW a lb ub y b (S k) o := by
        rw [dotProduct_eq_subsetLowerBound_add a lb ub y (S k),
          Finset.sum_eq_zero hzero_c, add_zero]
        dsimp only [satLinCutW]; rw [hμ_one]; ring
      have hge_b : b ≤ dotProduct a y := by
        have hnn := Finset.sum_nonneg fun i (_ : i ∈ S k) ↦ mul_sub_lowerCorner_nonneg a hy i
        rw [hdot_eq]; dsimp only [satLinCutW]; rw [hμ_one]; linarith
      exact subset_convexHull ℝ _ ⟨hy, by rw [← hdot_eq, satLin_of_mem_Icc hge_b (hdot_eq ▸ hWk_c)]⟩
    · set y₀ := lowerSplit a lb ub y μ; set y₁ := upperSplit a lb ub y μ
      have hsat₀ : satLin b c (dotProduct a y₀) = b := satLin_of_le_left hbc.le
        ((dotProduct_lowerSplit_le_subsetLowerBound a hy hμ_lt1 hI_k1).trans_lt hk_lt).le
      have hdot₁_eq := mul_dotProduct_upperSplit_of_split a hy hμ_pos hI_k hIc_k
      have hdot₁_ge : b ≤ dotProduct a y₁ := by
        have hnn := Finset.sum_nonneg fun i (_ : i ∈ S k) ↦ mul_sub_lowerCorner_nonneg a hy i
        exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left hk_ge hμ_pos.le]) hμ_pos
      have hdot₁_le : dotProduct a y₁ ≤ c := by
        have hcl : 0 < c - subsetLowerBound a lb ub (S (k + 1)) := by linarith
        have hbl : 0 < b - subsetLowerBound a lb ub (S (k + 1)) := by linarith
        have hA_eq : ∑ i ∈ S (k + 1), a i * (y i - lowerCorner a lb ub i) =
            ∑ i ∈ S k, a i * (y i - lowerCorner a lb ub i) +
              (subsetLowerBound a lb ub (S k) - subsetLowerBound a lb ub (S (k + 1))) * μ := by
          rw [hSk1, Finset.sum_insert ho_not, add_comm (a o * _),
            mul_sub_lowerCorner_eq_abs_mul_normCoord a hy o,
            ← subsetLowerBound_sub_insert_eq_abs a lb ub ho_not, ← hSk1]
        have hid : (c - subsetLowerBound a lb ub (S (k + 1))) *
            (satLinChordU a lb ub y b c (S (k + 1)) - satLinCutW a lb ub y b (S k) o) =
            (b - subsetLowerBound a lb ub (S (k + 1))) * ((c - subsetLowerBound a lb ub (S k)) * μ -
              ∑ i ∈ S k, a i * (y i - lowerCorner a lb ub i)) := by
          have hne : c - subsetLowerBound a lb ub (S (k + 1)) ≠ 0 := hcl.ne'
          dsimp only [satLinChordU, satLinCutW]; rw [hA_eq]; field_simp [hne]; ring
        have hgap := nonneg_of_mul_nonneg_right (by
          rw [← hid]; exact mul_nonneg hcl.le (sub_nonneg.mpr hWk_U)) hbl
        exact le_of_mul_le_mul_left (by linarith) hμ_pos
      have hw_eq : (1 - μ) * satLin b c (dotProduct a y₀) + μ * satLin b c (dotProduct a y₁) =
          satLinCutW a lb ub y b (S k) o := by
        rw [hsat₀, satLin_of_mem_Icc hdot₁_ge hdot₁_le]; dsimp only [satLinCutW]; linarith
      exact mem_convexHull_graphOnBox_of_split (lowerSplit_mem_box hy hμ_lt1)
        (upperSplit_mem_box hy hμ_pos) hμ_pos.le hμ_lt1.le
        (convex_combo_lowerSplit_upperSplit a lb ub y hμ_pos hμ_lt1) hw_eq

private lemma active_le_of_eq_Ur_min {n k r : ℕ} (hkn : k < n) (hkr : k + 1 ≤ r) (hrn : r ≤ n)
    (e : Fin n ≃ ι) {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (hs : IsActiveSorted a lb ub y e)
    {b c w_hi : ℝ} (hbc : b < c) (hk_ge : b ≤ subsetLowerBound a lb ub (prefixFinset e k))
    (hk_lt : subsetLowerBound a lb ub (prefixFinset e (k + 1)) < b)
    (hUr : satLinChordU a lb ub y b c (prefixFinset e r) = w_hi)
    (hw_le_Wk : w_hi ≤ satLinCutW a lb ub y b (prefixFinset e k) (e ⟨k, hkn⟩))
    (hr_min : ∀ m ∈ Finset.Icc (k + 1) n, m < r →
      w_hi < satLinChordU a lb ub y b c (prefixFinset e m)) :
    ∀ i ∈ prefixFinset e r, a i ≠ 0 → upperCorner a lb ub i ≠ lowerCorner a lb ub i →
      normCoord a lb ub y i ≤ (∑ i ∈ prefixFinset e r, a i * (y i - lowerCorner a lb ub i)) /
        (c - subsetLowerBound a lb ub (prefixFinset e r)) := by
  set S := prefixFinset e; set A_r := ∑ i ∈ S r, a i * (y i - lowerCorner a lb ub i)
  set μ := A_r / (c - subsetLowerBound a lb ub (S r))
  have hSl_lt : ∀ m, k + 1 ≤ m → subsetLowerBound a lb ub (S m) < b := fun m hm ↦
    (subsetLowerBound_anti a (le_of_mem_box hy) (prefixFinset_mono e hm)).trans_lt hk_lt
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hcl : 0 < c - subsetLowerBound a lb ub (S r) := by linarith [hSl_lt r hkr]
  have hUr_eq : satLinChordU a lb ub y b c (S r) = b + (c - b) * μ := by
    dsimp only [satLinChordU, μ, A_r]; ring
  have hAr_mul : A_r = (c - subsetLowerBound a lb ub (S r)) * μ := by
    have hne : c - subsetLowerBound a lb ub (S r) ≠ 0 := hcl.ne'; dsimp only [μ]; field_simp [hne]
  rcases eq_or_lt_of_le hkr with hkr_eq | hkr_lt
  · set kFin : Fin n := ⟨k, hkn⟩; set o := e kFin
    have hSk1 : S (k + 1) = insert o (S k) := prefixFinset_succ e kFin
    have ho_not : o ∉ S k := apply_notMem_prefixFinset e kFin
    obtain ⟨_, hao, _, hneo⟩ := nondegenerate_of_subsetLowerBound_insert_lt (by
      rw [← hSk1]; exact hk_lt.trans_le hk_ge :
      subsetLowerBound a lb ub (insert o (S k)) < subsetLowerBound a lb ub (S k))
    have hSr_k1 : S r = S (k + 1) := by rw [← hkr_eq]
    have hbl : 0 < b - subsetLowerBound a lb ub (S (k + 1)) := by linarith
    have hA_eq : A_r = ∑ i ∈ S k, a i * (y i - lowerCorner a lb ub i) +
        (subsetLowerBound a lb ub (S k) - subsetLowerBound a lb ub (S (k + 1))) *
          normCoord a lb ub y o := by
      dsimp only [A_r]; rw [hSr_k1, hSk1, Finset.sum_insert ho_not, add_comm (a o * _),
        mul_sub_lowerCorner_eq_abs_mul_normCoord a hy o,
        ← subsetLowerBound_sub_insert_eq_abs a lb ub ho_not, ← hSk1]
    have hleWk : b + (c - b) * μ ≤ satLinCutW a lb ub y b (S k) o := by
      rw [← hUr_eq, hUr]; exact hw_le_Wk
    have hdiff : (b - subsetLowerBound a lb ub (S (k + 1))) * (normCoord a lb ub y o - μ) ≤ 0 := by
      dsimp only [satLinCutW] at hleWk; rw [hSr_k1] at hAr_mul; linarith
    have ho_le : normCoord a lb ub y o ≤ μ := by linarith [nonpos_of_mul_nonpos_right hdiff hbl]
    have hst := sortedThreshold_succ_of_active a lb ub y e kFin hao hneo
    intro i hi hai hnei; rw [hSr_k1] at hi
    exact (hst ▸ normCoord_le_sortedThreshold_of_mem hy hs hi hai hnei).trans ho_le
  · set m := r - 1
    have hr_eq_m : r = m + 1 := (Nat.sub_add_cancel (Nat.one_le_of_lt hkr_lt)).symm
    have hkm : k + 1 ≤ m := Nat.le_pred_of_lt hkr_lt
    have hm_lt_r : m < r := by dsimp only [m]; omega
    have hmn : m < n := hm_lt_r.trans_le hrn
    have hUm_gt : satLinChordU a lb ub y b c (S r) < satLinChordU a lb ub y b c (S m) :=
      hUr.symm ▸ hr_min m (Finset.mem_Icc.mpr ⟨hkm, hmn.le⟩) hm_lt_r
    set mFin : Fin n := ⟨m, hmn⟩; set om := e mFin
    have hSr_ins : S r = insert om (S m) := by rw [hr_eq_m]; exact prefixFinset_succ e mFin
    have hom_not : om ∉ S m := apply_notMem_prefixFinset e mFin
    have hclm : 0 < c - subsetLowerBound a lb ub (S m) := by linarith [hSl_lt m hkm]
    have hA_eq : A_r = ∑ i ∈ S m, a i * (y i - lowerCorner a lb ub i) +
        |a om| * (ub om - lb om) * normCoord a lb ub y om := by
      dsimp only [A_r]; rw [hSr_ins, Finset.sum_insert hom_not, add_comm (a om * _),
        mul_sub_lowerCorner_eq_abs_mul_normCoord a hy om]
    have hlm_diff : subsetLowerBound a lb ub (S m) - subsetLowerBound a lb ub (S r) =
        |a om| * (ub om - lb om) := by
      rw [hSr_ins]; exact subsetLowerBound_sub_insert_eq_abs a lb ub hom_not
    have hid : (c - subsetLowerBound a lb ub (S m)) *
        (satLinChordU a lb ub y b c (S r) - satLinChordU a lb ub y b c (S m)) =
        (c - b) * (|a om| * (ub om - lb om)) * (normCoord a lb ub y om - μ) := by
      have hne : c - subsetLowerBound a lb ub (S m) ≠ 0 := hclm.ne'
      have hAm : ∑ i ∈ S m, a i * (y i - lowerCorner a lb ub i) =
          (c - subsetLowerBound a lb ub (S r)) * μ -
            |a om| * (ub om - lb om) * normCoord a lb ub y om := by linarith
      have hlr_eq : subsetLowerBound a lb ub (S r) =
          subsetLowerBound a lb ub (S m) - |a om| * (ub om - lb om) := by linarith
      rw [hUr_eq]; dsimp only [satLinChordU]; rw [hAm, hlr_eq]; field_simp [hne]; ring
    have hneg : (c - b) * (|a om| * (ub om - lb om)) * (normCoord a lb ub y om - μ) < 0 := by
      rw [← hid]; exact mul_neg_of_pos_of_neg hclm (sub_neg.mpr hUm_gt)
    have hcm_pos : 0 < |a om| * (ub om - lb om) := by
      by_contra hle0
      have h0 : |a om| * (ub om - lb om) = 0 := le_antisymm (not_lt.mp hle0)
        (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (le_of_mem_box hy om)))
      rw [h0, mul_zero, zero_mul] at hneg; exact lt_irrefl 0 hneg
    obtain ⟨_, haom, _, hneom⟩ := nondegenerate_of_subsetLowerBound_insert_lt (by
      rw [← hSr_ins]; linarith :
      subsetLowerBound a lb ub (insert om (S m)) < subsetLowerBound a lb ub (S m))
    have hom_le : normCoord a lb ub y om ≤ μ := by
      linarith [neg_of_mul_neg_right hneg (mul_pos hcb hcm_pos).le]
    have hst := sortedThreshold_succ_of_active a lb ub y e mFin haom hneom
    intro i hi hai hnei; rw [hr_eq_m] at hi
    exact (hst ▸ normCoord_le_sortedThreshold_of_mem hy hs hi hai hnei).trans hom_le

private lemma active_ge_compl_of_eq_Ur_le {n k r : ℕ} (hkr : k + 1 ≤ r) (e : Fin n ≃ ι)
    {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (hs : IsActiveSorted a lb ub y e)
    {b c w_hi : ℝ} (hbc : b < c) (hk_lt : subsetLowerBound a lb ub (prefixFinset e (k + 1)) < b)
    (hUr : satLinChordU a lb ub y b c (prefixFinset e r) = w_hi)
    (hw_le_U : ∀ m ∈ Finset.Icc (k + 1) n, w_hi ≤ satLinChordU a lb ub y b c (prefixFinset e m)) :
    ∀ j ∈ (prefixFinset e r)ᶜ, a j ≠ 0 → upperCorner a lb ub j ≠ lowerCorner a lb ub j →
      (∑ i ∈ prefixFinset e r, a i * (y i - lowerCorner a lb ub i)) /
        (c - subsetLowerBound a lb ub (prefixFinset e r)) ≤ normCoord a lb ub y j := by
  intro j hj haj hnej
  set S := prefixFinset e; set A_r := ∑ i ∈ S r, a i * (y i - lowerCorner a lb ub i)
  set μ := A_r / (c - subsetLowerBound a lb ub (S r)); set m := (e.symm j).val
  have hSl_lt : ∀ q, k + 1 ≤ q → subsetLowerBound a lb ub (S q) < b := fun q hq ↦
    (subsetLowerBound_anti a (le_of_mem_box hy) (prefixFinset_mono e hq)).trans_lt hk_lt
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hcl : 0 < c - subsetLowerBound a lb ub (S r) := by linarith [hSl_lt r hkr]
  have hrm : r ≤ m := not_lt.mp ((mem_prefixFinset e r j).not.mp (Finset.mem_compl.mp hj))
  have hkm1 : k + 1 ≤ m + 1 := hkr.trans (Nat.le_succ_of_le hrm)
  have hUr_le : satLinChordU a lb ub y b c (S r) ≤ satLinChordU a lb ub y b c (S (m + 1)) :=
    hUr.symm ▸ hw_le_U (m + 1) (Finset.mem_Icc.mpr ⟨hkm1, (e.symm j).isLt⟩)
  have hclm1 : 0 < c - subsetLowerBound a lb ub (S (m + 1)) := by linarith [hSl_lt (m + 1) hkm1]
  have hsub : S r ⊆ S (m + 1) := prefixFinset_mono e (Nat.le_succ_of_le hrm)
  set Tdiff := S (m + 1) \ S r
  have hsum_diff : ∑ i ∈ S (m + 1), a i * (y i - lowerCorner a lb ub i) - A_r =
      ∑ s ∈ Tdiff, a s * (y s - lowerCorner a lb ub s) := by
    dsimp only [A_r, Tdiff]; rw [← Finset.sum_sdiff hsub]; ring
  have hl_diff : subsetLowerBound a lb ub (S r) - subsetLowerBound a lb ub (S (m + 1)) =
      ∑ s ∈ Tdiff, |a s| * (ub s - lb s) := by
    rw [subsetLowerBound_eq_boxMax_sub, subsetLowerBound_eq_boxMax_sub]
    dsimp only [Tdiff]; rw [← Finset.sum_sdiff hsub]; ring
  have hdiff_le : ∑ s ∈ Tdiff, a s * (y s - lowerCorner a lb ub s) ≤
      (subsetLowerBound a lb ub (S r) - subsetLowerBound a lb ub (S (m + 1))) *
        normCoord a lb ub y j := by
    rw [hl_diff, Finset.sum_mul]
    refine Finset.sum_le_sum fun s hs_mem ↦ ?_
    rw [mul_sub_lowerCorner_eq_abs_mul_normCoord a hy s]
    by_cases has : a s = 0
    · simp [has]
    · by_cases hnes : upperCorner a lb ub s = lowerCorner a lb ub s
      · rw [(upperCorner_eq_lowerCorner_iff a lb ub s).mp hnes]; simp
      · have hs_le : e.symm s ≤ e.symm j := by
          rw [Fin.le_def]; exact Nat.le_of_lt_succ
            ((mem_prefixFinset e (m + 1) s).mp (Finset.mem_sdiff.mp hs_mem).1)
        have hzs : normCoord a lb ub y s ≤ normCoord a lb ub y j := by
          simpa using hs (e.symm s) (e.symm j) hs_le (by simpa using has)
            (by simpa using hnes) (by simpa using haj) (by simpa using hnej)
        exact mul_le_mul_of_nonneg_left hzs
          (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (le_of_mem_box hy s)))
  have hj_mem : j ∈ Tdiff := Finset.mem_sdiff.mpr
    ⟨(mem_prefixFinset e (m + 1) j).mpr (Nat.lt_succ_self m), by rwa [Finset.mem_compl] at hj⟩
  have hj_pos : 0 < |a j| * (ub j - lb j) := mul_pos (abs_pos.mpr haj) (sub_pos.mpr
    (lt_of_le_of_ne (le_of_mem_box hy j) ((upperCorner_eq_lowerCorner_iff a lb ub j).not.mp hnej)))
  have hl_diff_pos : 0 < subsetLowerBound a lb ub (S r) - subsetLowerBound a lb ub (S (m + 1)) := by
    rw [hl_diff]; exact hj_pos.trans_le (Finset.single_le_sum
      (fun s _ ↦ mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (le_of_mem_box hy s))) hj_mem)
  have hAr_mul : A_r = (c - subsetLowerBound a lb ub (S r)) * μ := by
    have hne : c - subsetLowerBound a lb ub (S r) ≠ 0 := hcl.ne'; dsimp only [μ]; field_simp [hne]
  have hUr_eq : satLinChordU a lb ub y b c (S r) = b + (c - b) * μ := by
    dsimp only [satLinChordU, μ, A_r]; ring
  have hle_prod : (c - subsetLowerBound a lb ub (S (m + 1))) *
      (satLinChordU a lb ub y b c (S (m + 1)) - satLinChordU a lb ub y b c (S r)) ≤
      (c - b) * (subsetLowerBound a lb ub (S r) - subsetLowerBound a lb ub (S (m + 1))) *
        (normCoord a lb ub y j - μ) := by
    have hne : c - subsetLowerBound a lb ub (S (m + 1)) ≠ 0 := hclm1.ne'
    have hlhs : (c - subsetLowerBound a lb ub (S (m + 1))) *
        (satLinChordU a lb ub y b c (S (m + 1)) - satLinChordU a lb ub y b c (S r)) =
        (c - b) * ((∑ i ∈ S (m + 1), a i * (y i - lowerCorner a lb ub i) - A_r) -
          (subsetLowerBound a lb ub (S r) - subsetLowerBound a lb ub (S (m + 1))) * μ) := by
      rw [hUr_eq]; dsimp only [satLinChordU]; rw [hAr_mul]; field_simp [hne]; ring
    rw [hlhs, hsum_diff]
    have h1 : ∑ s ∈ Tdiff, a s * (y s - lowerCorner a lb ub s) -
        (subsetLowerBound a lb ub (S r) - subsetLowerBound a lb ub (S (m + 1))) * μ ≤
        (subsetLowerBound a lb ub (S r) - subsetLowerBound a lb ub (S (m + 1))) *
          (normCoord a lb ub y j - μ) := by rw [mul_sub]; linarith [hdiff_le]
    calc (c - b) * _ ≤ (c - b) * _ := mul_le_mul_of_nonneg_left h1 hcb.le
      _ = _ := by ring
  have hdiff_nn : 0 ≤ normCoord a lb ub y j - μ :=
    nonneg_of_mul_nonneg_right ((mul_nonneg hclm1.le (sub_nonneg.mpr hUr_le)).trans hle_prod)
      (mul_pos hcb hl_diff_pos)
  exact sub_nonneg.mp hdiff_nn

private lemma mem_convexHull_of_eq_Ur {n k : ℕ} (hkn : k < n) (e : Fin n ≃ ι)
    {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (hs : IsActiveSorted a lb ub y e)
    {b c w_hi : ℝ} (hbc : b < c) (hbmin : boxMin a lb ub < b)
    (hk_ge : b ≤ subsetLowerBound a lb ub (prefixFinset e k))
    (hk_lt : subsetLowerBound a lb ub (prefixFinset e (k + 1)) < b)
    (hw_le_c : w_hi ≤ c)
    (hw_le_Wk : w_hi ≤ satLinCutW a lb ub y b (prefixFinset e k) (e ⟨k, hkn⟩))
    (hw_le_U : ∀ m ∈ Finset.Icc (k + 1) n, w_hi ≤ satLinChordU a lb ub y b c (prefixFinset e m))
    {r0 : ℕ} (hr0_icc : r0 ∈ Finset.Icc (k + 1) n)
    (hr0_eq : satLinChordU a lb ub y b c (prefixFinset e r0) = w_hi) :
    (y, w_hi) ∈ convexHull ℝ (graphOnBox a lb ub (satLin b c)) := by
  set S := prefixFinset e
  let T := (Finset.Icc (k + 1) n).filter (fun m ↦ satLinChordU a lb ub y b c (S m) = w_hi)
  have hT_ne : T.Nonempty := ⟨r0, Finset.mem_filter.mpr ⟨hr0_icc, hr0_eq⟩⟩
  set r := T.min' hT_ne
  have hr_mem := Finset.mem_filter.mp (Finset.min'_mem T hT_ne)
  have hkr : k + 1 ≤ r := (Finset.mem_Icc.mp hr_mem.1).1
  have hrn : r ≤ n := (Finset.mem_Icc.mp hr_mem.1).2
  have hUr : satLinChordU a lb ub y b c (S r) = w_hi := hr_mem.2
  have hr_min : ∀ m ∈ Finset.Icc (k + 1) n, m < r →
      w_hi < satLinChordU a lb ub y b c (S m) := fun m hm hmr ↦
    lt_of_le_of_ne (hw_le_U m hm) fun heq ↦
      (not_lt.mpr (Finset.min'_le T m (Finset.mem_filter.mpr ⟨hm, heq.symm⟩))) hmr
  have hrl : subsetLowerBound a lb ub (S r) < b :=
    (subsetLowerBound_anti a (le_of_mem_box hy) (prefixFinset_mono e hkr)).trans_lt hk_lt
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hcl : 0 < c - subsetLowerBound a lb ub (S r) := by linarith
  set A_r := ∑ i ∈ S r, a i * (y i - lowerCorner a lb ub i)
  set μ := A_r / (c - subsetLowerBound a lb ub (S r))
  have hUr_eq : satLinChordU a lb ub y b c (S r) = b + (c - b) * μ := by
    dsimp only [satLinChordU, μ, A_r]; ring
  have hAr_mul : A_r = (c - subsetLowerBound a lb ub (S r)) * μ := by
    have hne : c - subsetLowerBound a lb ub (S r) ≠ 0 := hcl.ne'; dsimp only [μ]; field_simp [hne]
  have hμ0 : 0 ≤ μ :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_sub_lowerCorner_nonneg a hy i) hcl.le
  have hμ1 : μ ≤ 1 := by
    have hUc : satLinChordU a lb ub y b c (S r) ≤ c := hUr.symm ▸ hw_le_c
    rw [hUr_eq] at hUc; exact le_of_mul_le_mul_left (by linarith : (c - b) * μ ≤ (c - b) * 1) hcb
  rcases eq_or_lt_of_le hμ0 with hμ_zero | hμ_pos
  · rw [show w_hi = b by rw [← hUr, hUr_eq, ← hμ_zero]; ring]
    exact mem_convexHull_of_zero_prefix hy hbc hrl
      (by change A_r = 0; rw [hAr_mul, ← hμ_zero, mul_zero])
  · rcases eq_or_lt_of_le hμ1 with hμ_one | hμ_lt1
    · have hwhi_c : w_hi = c := by rw [← hUr, hUr_eq, hμ_one]; ring
      rw [hwhi_c]
      have hcUn := hw_le_U n (Finset.mem_Icc.mpr ⟨hkn, le_rfl⟩)
      dsimp only [S] at hcUn
      rw [hwhi_c, prefixFinset_eq_univ e le_rfl] at hcUn
      exact mem_convexHull_of_eq_c hy hbc hbmin hcUn
    · have hI_r := active_le_of_eq_Ur_min hkn hkr hrn e hy hs hbc hk_ge hk_lt hUr hw_le_Wk hr_min
      have hIc_r := active_ge_compl_of_eq_Ur_le hkr e hy hs hbc hk_lt hUr hw_le_U
      set y₀ := lowerSplit a lb ub y μ; set y₁ := upperSplit a lb ub y μ
      have hsat₀ : satLin b c (dotProduct a y₀) = b := satLin_of_le_left hbc.le
        ((dotProduct_lowerSplit_le_subsetLowerBound a hy hμ_lt1 hI_r).trans_lt hrl).le
      have hdot₁_eq := mul_dotProduct_upperSplit_of_split a hy hμ_pos hI_r hIc_r
      have hdot₁ : dotProduct a y₁ = c := by
        dsimp only [A_r] at hAr_mul
        exact mul_left_cancel₀ hμ_pos.ne' (by rw [hdot₁_eq, hAr_mul]; ring)
      have hw_eq : (1 - μ) * satLin b c (dotProduct a y₀) + μ * satLin b c (dotProduct a y₁) =
          satLinChordU a lb ub y b c (S r) := by
        rw [hsat₀, satLin_of_right_le hdot₁.ge, hUr_eq]; ring
      rw [← hUr]
      exact mem_convexHull_graphOnBox_of_split (lowerSplit_mem_box hy hμ_lt1)
        (upperSplit_mem_box hy hμ_pos) hμ_pos.le hμ_lt1.le
        (convex_combo_lowerSplit_upperSplit a lb ub y hμ_pos hμ_lt1) hw_eq

private lemma exists_upper_mem_convexHull_of_prefix {n : ℕ} (e : Fin n ≃ ι)
    {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (hs : IsActiveSorted a lb ub y e)
    {b c w : ℝ} (hbc : b < c) (hwc : w ≤ c)
    (hwmax : boxMax a lb ub ≤ b → w ≤ b) (hwmin : b ≤ boxMin a lb ub → w ≤ dotProduct a y)
    (hU : ∀ r : ℕ, r ≤ n → subsetLowerBound a lb ub (prefixFinset e r) < b →
      w ≤ b + ((c - b) / (c - subsetLowerBound a lb ub (prefixFinset e r))) *
        ∑ i ∈ prefixFinset e r, a i * (y i - lowerCorner a lb ub i))
    (hW : ∀ r : Fin n, b ≤ subsetLowerBound a lb ub (prefixFinset e r.val) →
      subsetLowerBound a lb ub (prefixFinset e (r.val + 1)) < b →
      w ≤ b + ∑ i ∈ prefixFinset e r.val, a i * (y i - lowerCorner a lb ub i) +
        ((subsetLowerBound a lb ub (prefixFinset e r.val) - b) /
          (upperCorner a lb ub (e r) - lowerCorner a lb ub (e r))) *
          (y (e r) - lowerCorner a lb ub (e r))) :
    ∃ w_hi ≥ w, (y, w_hi) ∈ convexHull ℝ (graphOnBox a lb ub (satLin b c)) := by
  by_cases hmax : boxMax a lb ub ≤ b
  · exact ⟨b, hwmax hmax, subset_convexHull ℝ _ ⟨hy,
      (satLin_of_le_left hbc.le ((dotProduct_le_boxMax a hy).trans hmax)).symm⟩⟩
  · by_cases hmin : b ≤ boxMin a lb ub
    · refine ⟨satLin b c (dotProduct a y), ?_, subset_convexHull ℝ _ ⟨hy, rfl⟩⟩
      rw [satLin_def, max_eq_left (hmin.trans (boxMin_le_dotProduct a hy))]
      exact le_min (hwmin hmin) hwc
    · have hbmax : b < boxMax a lb ub := not_le.mp hmax
      have hbmin : boxMin a lb ub < b := not_le.mp hmin
      set S := prefixFinset e
      have hS0 : b ≤ subsetLowerBound a lb ub (S 0) := by
        simpa [S, prefixFinset_zero] using hbmax.le
      have hSn : subsetLowerBound a lb ub (S n) < b := by
        simpa [S, prefixFinset_eq_univ e le_rfl] using hbmin
      obtain ⟨k, _, hkn, hk_ge, hk_lt⟩ := exists_crossing_between
        (f := fun r ↦ subsetLowerBound a lb ub (S r)) (Nat.zero_le n) hS0 hSn
      obtain ⟨_, _, _, hneo⟩ := nondegenerate_of_subsetLowerBound_insert_lt (by
        rw [← prefixFinset_succ e ⟨k, hkn⟩]; exact hk_lt.trans_le hk_ge :
        subsetLowerBound a lb ub (insert (e ⟨k, hkn⟩) (S k)) < subsetLowerBound a lb ub (S k))
      let U : ℕ → ℝ := fun r ↦ satLinChordU a lb ub y b c (S r)
      let Wk := satLinCutW a lb ub y b (S k) (e ⟨k, hkn⟩)
      have hwWk : w ≤ Wk := by
        have h := hW ⟨k, hkn⟩ hk_ge hk_lt
        rwa [div_upperCorner_sub_lowerCorner_mul_eq a lb ub y hneo] at h
      have hSl_lt : ∀ r, k + 1 ≤ r → subsetLowerBound a lb ub (S r) < b := fun r hr ↦
        (subsetLowerBound_anti a (le_of_mem_box hy) (prefixFinset_mono e hr)).trans_lt hk_lt
      let cands : Finset ℝ := insert c (insert Wk ((Finset.Icc (k + 1) n).image U))
      have hcands_ne : cands.Nonempty := Finset.insert_nonempty _ _
      set w_hi := cands.min' hcands_ne
      have hw_hi : w ≤ w_hi := Finset.le_min' cands hcands_ne w fun x hx ↦ by
        simp only [cands, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hx
        rcases hx with rfl | rfl | ⟨r, ⟨hkr, hrn⟩, rfl⟩
        · exact hwc
        · exact hwWk
        · exact hU r hrn (hSl_lt r hkr)
      have hw_le_c : w_hi ≤ c := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
      have hw_le_Wk : w_hi ≤ Wk :=
        Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hw_le_U : ∀ r ∈ Finset.Icc (k + 1) n, w_hi ≤ U r := fun r hr ↦
        Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem U hr)))
      have hmem : w_hi ∈ cands := Finset.min'_mem cands hcands_ne
      simp only [cands, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hmem
      refine ⟨w_hi, hw_hi, ?_⟩
      rcases hmem with hc_eq | hWk_eq | ⟨r0, hr0_icc, hr0_eq⟩
      · rw [hc_eq]
        have hcUn := hw_le_U n (Finset.mem_Icc.mpr ⟨hkn, le_rfl⟩)
        dsimp only [U, S] at hcUn; rw [hc_eq, prefixFinset_eq_univ e le_rfl] at hcUn
        exact mem_convexHull_of_eq_c hy hbc hbmin hcUn
      · rw [hWk_eq]
        dsimp only [Wk, U, S] at hWk_eq hw_le_c hw_le_U
        exact mem_convexHull_of_eq_Wk hkn e hy hs hbc hk_ge hk_lt
          (by rw [← hWk_eq]; exact hw_le_c)
          (by rw [← hWk_eq]; exact hw_le_U (k + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hkn⟩))
      · exact mem_convexHull_of_eq_Ur hkn e hy hs hbc hbmin hk_ge hk_lt hw_le_c hw_le_Wk
          hw_le_U (Finset.mem_Icc.mpr hr0_icc) hr0_eq

private lemma exists_upper_mem_convexHull {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub)
    {b c w : ℝ} (hbc : b < c) (hupp : IsSatLinUpperEnvelope a lb ub b c y w) :
    ∃ w_hi ≥ w, (y, w_hi) ∈ convexHull ℝ (graphOnBox a lb ub (satLin b c)) := by
  obtain ⟨e, hm⟩ := exists_equiv_monotone_normCoord a lb ub y
  rcases (isSatLinUpperEnvelope_iff a lb ub b c y w).mp hupp with ⟨h1, h2, h3, h4, h5⟩
  exact exists_upper_mem_convexHull_of_prefix e hy (isActiveSorted_of_monotone hm) hbc h1 h2 h3
    (fun r _ hr ↦ h4 (prefixFinset e r) hr)
    (fun r h1' h2' ↦ by
      rw [prefixFinset_succ] at h2'
      exact h5 (prefixFinset e r.val) (e r) (apply_notMem_prefixFinset e r) h1' h2')

/-- Completeness: every point in the polytope `IsSatLinHullPolytope` belongs to
`convexHull ℝ (graphOnBox a lb ub (satLin b c))`. -/
theorem isSatLinHullPolytope_subset_convexHull_graphOnBox_satLin
    (a lb ub : ι → ℝ) {b c : ℝ} (hbc : b < c) :
    {p : (ι → ℝ) × ℝ | IsSatLinHullPolytope a lb ub b c p.1 p.2} ⊆
      convexHull ℝ (graphOnBox a lb ub (satLin b c)) := by
  rintro ⟨y, w⟩ hp
  rcases (isSatLinHullPolytope_iff a lb ub b c y w).mp hp with ⟨hy, hupp, hlow⟩
  obtain ⟨w_hi, hw_hi, hmem_hi⟩ := exists_upper_mem_convexHull hy hbc hupp
  have hupp_neg : IsSatLinUpperEnvelope (-a) lb ub (-c) (-b) y (-w) := by
    rwa [isSatLinLowerEnvelope_def] at hlow
  obtain ⟨w_neg, hw_neg, hmem_neg⟩ := exists_upper_mem_convexHull hy (by linarith) hupp_neg
  have hmem_lo : (y, -w_neg) ∈ convexHull ℝ (graphOnBox a lb ub (satLin b c)) := by
    rw [mem_convexHull_graphOnBox_neg_iff (satLin_neg hbc.le), neg_neg]
    exact hmem_neg
  exact mem_convexHull_graphOnBox_of_between hmem_lo hmem_hi (by linarith) hw_hi

/-- Exact polyhedral characterization of `convexHull ℝ (graphOnBox a lb ub (satLin b c))` when
`b < c`. -/
theorem mem_convexHull_graphOnBox_satLin_iff (a lb ub : ι → ℝ) {b c : ℝ} (hbc : b < c)
    (p : (ι → ℝ) × ℝ) :
    p ∈ convexHull ℝ (graphOnBox a lb ub (satLin b c)) ↔
      IsSatLinHullPolytope a lb ub b c p.1 p.2 :=
  ⟨fun hp ↦ convexHull_graphOnBox_satLin_subset a lb ub hbc hp,
    fun hp ↦ isSatLinHullPolytope_subset_convexHull_graphOnBox_satLin a lb ub hbc hp⟩

end Completeness

/-! ### Branch simplifications and sorted-prefix separation -/

section Separation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- When `boxMax a lb ub ≤ b`, the polytope collapses to `y ∈ box lb ub ∧ w = b`. -/
theorem isSatLinHullPolytope_iff_eq_left_of_boxMax_le {a lb ub : ι → ℝ} {b c : ℝ} (hbc : b < c)
    (hmax : boxMax a lb ub ≤ b) (y : ι → ℝ) (w : ℝ) :
    IsSatLinHullPolytope a lb ub b c y w ↔ y ∈ box lb ub ∧ w = b := by
  constructor
  · intro hp
    rcases (isSatLinHullPolytope_iff a lb ub b c y w).mp hp with ⟨hy, hupp, hlow⟩
    have hle : w ≤ b := ((isSatLinUpperEnvelope_iff a lb ub b c y w).mp hupp).2.1 hmax
    have hge : b ≤ w := ((isSatLinLowerEnvelope_iff a lb ub b c y w).mp hlow).1
    exact ⟨hy, le_antisymm hle hge⟩
  · rintro ⟨hy, hw⟩
    rw [hw]
    have hsat : satLin b c (dotProduct a y) = b :=
      satLin_of_le_left hbc.le ((dotProduct_le_boxMax a hy).trans hmax)
    have hupp := isSatLinUpperEnvelope_satLin (a := a) hy hbc
    have hlow := isSatLinLowerEnvelope_satLin (a := a) hy hbc
    rw [hsat] at hupp hlow
    exact ⟨hy, hupp, hlow⟩

/-- When `c ≤ boxMin a lb ub`, the polytope collapses to `y ∈ box lb ub ∧ w = c`. -/
theorem isSatLinHullPolytope_iff_eq_right_of_le_boxMin {a lb ub : ι → ℝ} {b c : ℝ} (hbc : b < c)
    (hmin : c ≤ boxMin a lb ub) (y : ι → ℝ) (w : ℝ) :
    IsSatLinHullPolytope a lb ub b c y w ↔ y ∈ box lb ub ∧ w = c := by
  constructor
  · intro hp
    rcases (isSatLinHullPolytope_iff a lb ub b c y w).mp hp with ⟨hy, hupp, hlow⟩
    have hle : w ≤ c := ((isSatLinUpperEnvelope_iff a lb ub b c y w).mp hupp).1
    have hge : c ≤ w := ((isSatLinLowerEnvelope_iff a lb ub b c y w).mp hlow).2.1 hmin
    exact ⟨hy, le_antisymm hle hge⟩
  · rintro ⟨hy, hw⟩
    rw [hw]
    have hsat : satLin b c (dotProduct a y) = c :=
      satLin_of_right_le (hmin.trans (boxMin_le_dotProduct a hy))
    have hupp := isSatLinUpperEnvelope_satLin (a := a) hy hbc
    have hlow := isSatLinLowerEnvelope_satLin (a := a) hy hbc
    rw [hsat] at hupp hlow
    exact ⟨hy, hupp, hlow⟩

/-- When `[boxMin a lb ub, boxMax a lb ub] ⊆ [b, c]`, the polytope collapses to
`y ∈ box lb ub ∧ w = dotProduct a y`. -/
theorem isSatLinHullPolytope_iff_eq_dotProduct_of_box_subset {a lb ub : ι → ℝ} {b c : ℝ}
    (hbc : b < c) (hmin : b ≤ boxMin a lb ub) (hmax : boxMax a lb ub ≤ c)
    (y : ι → ℝ) (w : ℝ) :
    IsSatLinHullPolytope a lb ub b c y w ↔ y ∈ box lb ub ∧ w = dotProduct a y := by
  constructor
  · intro hp
    rcases (isSatLinHullPolytope_iff a lb ub b c y w).mp hp with ⟨hy, hupp, hlow⟩
    have hle : w ≤ dotProduct a y :=
      ((isSatLinUpperEnvelope_iff a lb ub b c y w).mp hupp).2.2.1 hmin
    have hge : dotProduct a y ≤ w :=
      ((isSatLinLowerEnvelope_iff a lb ub b c y w).mp hlow).2.2.1 hmax
    exact ⟨hy, le_antisymm hle hge⟩
  · rintro ⟨hy, hw⟩
    rw [hw]
    have hsat : satLin b c (dotProduct a y) = dotProduct a y :=
      satLin_of_mem_Icc (hmin.trans (boxMin_le_dotProduct a hy))
        ((dotProduct_le_boxMax a hy).trans hmax)
    have hupp := isSatLinUpperEnvelope_satLin (a := a) hy hbc
    have hlow := isSatLinLowerEnvelope_satLin (a := a) hy hbc
    rw [hsat] at hupp hlow
    exact ⟨hy, hupp, hlow⟩

/-- Sorted-prefix separation equivalence for the saturated linear unit upper envelope:
given an active-sorted bijection `e` at `y ∈ box lb ub`, `IsSatLinUpperEnvelope` is equivalent to
the at most `n + 2` upper-envelope inequalities along the sorted prefix chain `prefixFinset e r`.
-/
theorem isSatLinUpperEnvelope_iff_prefix {n : ℕ} (e : Fin n ≃ ι)
    {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (hs : IsActiveSorted a lb ub y e)
    {b c w : ℝ} (hbc : b < c) :
    IsSatLinUpperEnvelope a lb ub b c y w ↔
      w ≤ c ∧
      (boxMax a lb ub ≤ b → w ≤ b) ∧
      (b ≤ boxMin a lb ub → w ≤ dotProduct a y) ∧
      (∀ r : ℕ, r ≤ n → subsetLowerBound a lb ub (prefixFinset e r) < b →
        w ≤ b + ((c - b) / (c - subsetLowerBound a lb ub (prefixFinset e r))) *
          ∑ i ∈ prefixFinset e r, a i * (y i - lowerCorner a lb ub i)) ∧
      (∀ r : Fin n, b ≤ subsetLowerBound a lb ub (prefixFinset e r.val) →
        subsetLowerBound a lb ub (prefixFinset e (r.val + 1)) < b →
        w ≤ b + ∑ i ∈ prefixFinset e r.val, a i * (y i - lowerCorner a lb ub i) +
          ((subsetLowerBound a lb ub (prefixFinset e r.val) - b) /
            (upperCorner a lb ub (e r) - lowerCorner a lb ub (e r))) *
            (y (e r) - lowerCorner a lb ub (e r))) := by
  constructor
  · intro hupp
    rcases (isSatLinUpperEnvelope_iff a lb ub b c y w).mp hupp with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, fun r _ hr ↦ h4 (prefixFinset e r) hr, fun r h1' h2' ↦ ?_⟩
    rw [prefixFinset_succ] at h2'
    exact h5 (prefixFinset e r.val) (e r) (apply_notMem_prefixFinset e r) h1' h2'
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨w_hi, hw_hi, hmem⟩ :=
      exists_upper_mem_convexHull_of_prefix e hy hs hbc h1 h2 h3 h4 h5
    have hpoly := convexHull_graphOnBox_satLin_subset a lb ub hbc hmem
    have hupp_hi : IsSatLinUpperEnvelope a lb ub b c y w_hi :=
      ((isSatLinHullPolytope_iff a lb ub b c y w_hi).mp hpoly).2.1
    exact isSatLinUpperEnvelope_mono hupp_hi hw_hi

/-- Dual sorted-suffix separation equivalence for `IsSatLinLowerEnvelope` along the reversed
sorted chain `suffixFinset e r`. -/
theorem isSatLinLowerEnvelope_iff_suffix {n : ℕ} (e : Fin n ≃ ι)
    {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (hs : IsActiveSorted a lb ub y e)
    {b c w : ℝ} (hbc : b < c) :
    IsSatLinLowerEnvelope a lb ub b c y w ↔
      b ≤ w ∧
      (c ≤ boxMin a lb ub → c ≤ w) ∧
      (boxMax a lb ub ≤ c → dotProduct a y ≤ w) ∧
      (∀ r : ℕ, r ≤ n → c < subsetUpperBound a lb ub (suffixFinset e r) →
        c + ((b - c) / (b - subsetUpperBound a lb ub (suffixFinset e r))) *
          ∑ i ∈ suffixFinset e r, a i * (y i - upperCorner a lb ub i) ≤ w) ∧
      (∀ r : Fin n, subsetUpperBound a lb ub (suffixFinset e (r.val + 1)) ≤ c →
        c < subsetUpperBound a lb ub (suffixFinset e r.val) →
        c + ∑ i ∈ suffixFinset e (r.val + 1), a i * (y i - upperCorner a lb ub i) +
          ((subsetUpperBound a lb ub (suffixFinset e (r.val + 1)) - c) /
            (lowerCorner a lb ub (e r) - upperCorner a lb ub (e r))) *
            (y (e r) - upperCorner a lb ub (e r)) ≤ w) := by
  rw [isSatLinLowerEnvelope_def,
    isSatLinUpperEnvelope_iff_prefix (Fin.revPerm.trans e) hy (isActiveSorted_neg_revPerm hs)
      (by linarith)]
  have hmax : boxMax (-a) lb ub ≤ -c ↔ c ≤ boxMin a lb ub := by
    rw [boxMax_neg]; exact neg_le_neg_iff
  have hmin : -c ≤ boxMin (-a) lb ub ↔ boxMax a lb ub ≤ c := by
    rw [boxMin_neg]; exact neg_le_neg_iff
  refine and_congr (by constructor <;> intro h <;> linarith) (and_congr ?_ (and_congr ?_
    (and_congr ?_ ?_)))
  · rw [hmax]; exact ⟨fun h h1 ↦ by linarith [h h1], fun h h1 ↦ by linarith [h h1]⟩
  · rw [hmin, neg_dotProduct]; exact ⟨fun h h1 ↦ by linarith [h h1], fun h h1 ↦ by linarith [h h1]⟩
  · constructor
    · intro h r hr hr_lt
      have hk := Nat.sub_le n r
      have hp : prefixFinset (Fin.revPerm.trans e) (n - r) = suffixFinset e r := by
        rw [prefixFinset_revPerm_eq_suffixFinset e hk, Nat.sub_sub_self hr]
      have h_lt' : subsetLowerBound (-a) lb ub (prefixFinset (Fin.revPerm.trans e) (n - r)) <
          -c := by rw [hp, subsetLowerBound_neg_eq_neg_subsetUpperBound]; linarith
      have hi := h (n - r) hk h_lt'; rw [hp] at hi
      exact (satlin_chord_neg_le_iff a lb ub y b c w (suffixFinset e r)).mp hi
    · intro h k hk hk_lt
      have hp : prefixFinset (Fin.revPerm.trans e) k = suffixFinset e (n - k) :=
        prefixFinset_revPerm_eq_suffixFinset e hk
      have h_lt' : c < subsetUpperBound a lb ub (suffixFinset e (n - k)) := by
        rw [hp, subsetLowerBound_neg_eq_neg_subsetUpperBound] at hk_lt; linarith
      rw [hp]
      exact (satlin_chord_neg_le_iff a lb ub y b c w (suffixFinset e (n - k))).mpr
        (h (n - k) (Nat.sub_le n k) h_lt')
  · constructor
    · intro h r h1 h2
      set k := Fin.rev r
      have hk1 : n - k.val = r.val + 1 := by simp [k, Fin.val_rev]; omega
      have hp1 : prefixFinset (Fin.revPerm.trans e) k.val = suffixFinset e (r.val + 1) := by
        rw [prefixFinset_revPerm_eq_suffixFinset e k.isLt.le, hk1]
      have hp2 : prefixFinset (Fin.revPerm.trans e) (k.val + 1) = suffixFinset e r.val := by
        rw [prefixFinset_revPerm_eq_suffixFinset e k.isLt, show n - (k.val + 1) = r.val by
          simp [k, Fin.val_rev]; omega]
      have hek : (Fin.revPerm.trans e) k = e r := by simp [k]
      have hlt_u : subsetUpperBound a lb ub (insert (e r) (suffixFinset e (r.val + 1))) >
          subsetUpperBound a lb ub (suffixFinset e (r.val + 1)) := by
        rw [← suffixFinset_eq_insert e r]; linarith
      obtain ⟨_, ha, _, _⟩ := nondegenerate_of_subsetUpperBound_lt_insert hlt_u
      have hi := h k (by rw [hp1, subsetLowerBound_neg_eq_neg_subsetUpperBound]; linarith)
        (by rw [hp2, subsetLowerBound_neg_eq_neg_subsetUpperBound]; linarith)
      rw [hp1, hek] at hi; exact (satlin_cut_neg_le_iff ha).mp hi
    · intro h k h1 h2
      set r := Fin.rev k
      have hk1 : n - k.val = r.val + 1 := by simp [r, Fin.val_rev]; omega
      have hp1 : prefixFinset (Fin.revPerm.trans e) k.val = suffixFinset e (r.val + 1) := by
        rw [prefixFinset_revPerm_eq_suffixFinset e k.isLt.le, hk1]
      have hp2 : prefixFinset (Fin.revPerm.trans e) (k.val + 1) = suffixFinset e r.val := by
        rw [prefixFinset_revPerm_eq_suffixFinset e k.isLt, show n - (k.val + 1) = r.val by
          simp [r, Fin.val_rev]]
      have hek : (Fin.revPerm.trans e) k = e r := by simp [r, Equiv.trans_apply, Fin.revPerm_apply]
      have h1' : subsetUpperBound a lb ub (suffixFinset e (r.val + 1)) ≤ c := by
        rw [hp1, subsetLowerBound_neg_eq_neg_subsetUpperBound] at h1; linarith
      have h2' : c < subsetUpperBound a lb ub (suffixFinset e r.val) := by
        rw [hp2, subsetLowerBound_neg_eq_neg_subsetUpperBound] at h2; linarith
      have hlt_u : subsetUpperBound a lb ub (insert (e r) (suffixFinset e (r.val + 1))) >
          subsetUpperBound a lb ub (suffixFinset e (r.val + 1)) := by
        rw [← suffixFinset_eq_insert e r]; linarith
      obtain ⟨_, ha, _, _⟩ := nondegenerate_of_subsetUpperBound_lt_insert hlt_u
      rw [hp1, hek]; exact (satlin_cut_neg_le_iff ha).mpr (h r h1' h2')

end Separation

/-! ### Mixed-integer big-M formulation -/

section BigM

variable {ι : Type*} [Fintype ι]

/-- Mixed-integer linear big-$M$ formulation of `w = satLin b c (dotProduct a y)` using binary
indicators `ω, ζ ∈ {0, 1}` and valid affine-form bounds `[mLo, mHi]`. -/
def IsSatLinBigM (a : ι → ℝ) (b c mLo mHi : ℝ) (y : ι → ℝ) (w ω ζ : ℝ) : Prop :=
  (ω = 0 ∨ ω = 1) ∧ (ζ = 0 ∨ ζ = 1) ∧ b ≤ w ∧ w ≤ c ∧
  c - (c - b) * (1 - ω) ≤ w ∧ w ≤ b + (c - b) * (1 - ζ) ∧
  dotProduct a y - (mHi - mLo) * ω ≤ w ∧ w ≤ dotProduct a y + (mHi - mLo) * ζ ∧
  c + (mLo - c) * (1 - ω) ≤ dotProduct a y ∧ dotProduct a y ≤ c + (mHi - c) * ω ∧
  b + (mLo - b) * ζ ≤ dotProduct a y ∧ dotProduct a y ≤ b + (mHi - b) * (1 - ζ)

/-- Definitional equality for `IsSatLinBigM`. -/
theorem isSatLinBigM_def (a : ι → ℝ) (b c mLo mHi : ℝ) (y : ι → ℝ) (w ω ζ : ℝ) :
    IsSatLinBigM a b c mLo mHi y w ω ζ =
      ((ω = 0 ∨ ω = 1) ∧ (ζ = 0 ∨ ζ = 1) ∧ b ≤ w ∧ w ≤ c ∧
      c - (c - b) * (1 - ω) ≤ w ∧ w ≤ b + (c - b) * (1 - ζ) ∧
      dotProduct a y - (mHi - mLo) * ω ≤ w ∧ w ≤ dotProduct a y + (mHi - mLo) * ζ ∧
      c + (mLo - c) * (1 - ω) ≤ dotProduct a y ∧ dotProduct a y ≤ c + (mHi - c) * ω ∧
      b + (mLo - b) * ζ ≤ dotProduct a y ∧ dotProduct a y ≤ b + (mHi - b) * (1 - ζ)) := rfl

/-- Logical equivalence unfolding `IsSatLinBigM`. -/
@[simp, grind =]
theorem isSatLinBigM_iff (a : ι → ℝ) (b c mLo mHi : ℝ) (y : ι → ℝ) (w ω ζ : ℝ) :
    IsSatLinBigM a b c mLo mHi y w ω ζ ↔
      (ω = 0 ∨ ω = 1) ∧ (ζ = 0 ∨ ζ = 1) ∧ b ≤ w ∧ w ≤ c ∧
      c - (c - b) * (1 - ω) ≤ w ∧ w ≤ b + (c - b) * (1 - ζ) ∧
      dotProduct a y - (mHi - mLo) * ω ≤ w ∧ w ≤ dotProduct a y + (mHi - mLo) * ζ ∧
      c + (mLo - c) * (1 - ω) ≤ dotProduct a y ∧ dotProduct a y ≤ c + (mHi - c) * ω ∧
      b + (mLo - b) * ζ ≤ dotProduct a y ∧ dotProduct a y ≤ b + (mHi - b) * (1 - ζ) := Iff.rfl

/-- Exactness of the mixed-integer big-$M$ formulation: when `b < c`, `mLo ≤ b`, `c ≤ mHi`, and
`dotProduct a y ∈ [mLo, mHi]`, there exist `ω, ζ` satisfying `IsSatLinBigM` if and only if
`w = satLin b c (dotProduct a y)`. -/
theorem exists_isSatLinBigM_iff {a : ι → ℝ} {b c mLo mHi : ℝ} {y : ι → ℝ} {w : ℝ}
    (hbc : b < c) (hlo : mLo ≤ b) (hhi : c ≤ mHi)
    (hyl : mLo ≤ dotProduct a y) (hyu : dotProduct a y ≤ mHi) :
    (∃ ω ζ : ℝ, IsSatLinBigM a b c mLo mHi y w ω ζ) ↔ w = satLin b c (dotProduct a y) := by
  constructor
  · rintro ⟨ω, ζ, hω, hζ, hbw, hwc, h1, h2, h3, h4, h5, h6, h7, h8⟩
    rcases hω with rfl | rfl <;> rcases hζ with rfl | rfl
    · rw [show w = dotProduct a y by linarith,
        satLin_of_mem_Icc (by linarith) (by linarith)]
    · rw [show w = b by linarith, satLin_of_le_left hbc.le (by linarith)]
    · rw [show w = c by linarith, satLin_of_right_le (by linarith)]
    · linarith
  · rintro rfl
    rcases le_total (dotProduct a y) b with hleb | hgeb
    · refine ⟨0, 1, Or.inl rfl, Or.inr rfl, ?_⟩
      rw [satLin_of_le_left hbc.le hleb]
      exact ⟨le_rfl, hbc.le, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith⟩
    · rcases le_total c (dotProduct a y) with hgec | hlec
      · refine ⟨1, 0, Or.inr rfl, Or.inl rfl, ?_⟩
        rw [satLin_of_right_le hgec]
        exact ⟨hbc.le, le_rfl, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith⟩
      · refine ⟨0, 0, Or.inl rfl, Or.inl rfl, ?_⟩
        rw [satLin_of_mem_Icc hgeb hlec]
        exact ⟨hgeb, hlec, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith⟩

end BigM

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma twoDim_box_eval :
    let a : Fin 2 → ℝ := ![1, 1]; let lb : Fin 2 → ℝ := ![0, -3]
    let ub : Fin 2 → ℝ := ![2, 1]; let y : Fin 2 → ℝ := ![2, -2]
    y ∈ box lb ub ∧ boxMin a lb ub = -3 ∧ boxMax a lb ub = 3 ∧ dotProduct a y = 0 ∧
      lowerCorner a lb ub = lb ∧ upperCorner a lb ub = ub := by
  intro a lb ub y
  have hy : y ∈ box lb ub := fun i ↦ by fin_cases i <;> norm_num [lb, ub, y]
  have hlc : lowerCorner a lb ub = lb := funext fun i ↦ by
    fin_cases i <;> exact lowerCorner_of_nonneg lb ub (by norm_num [a])
  have huc : upperCorner a lb ub = ub := funext fun i ↦ by
    fin_cases i <;> exact upperCorner_of_nonneg lb ub (by norm_num [a])
  have hmin : boxMin a lb ub = -3 := by rw [boxMin_eq_sum, hlc, Fin.sum_univ_two]; norm_num [a, lb]
  have hmax : boxMax a lb ub = 3 := by rw [boxMax_eq_sum, huc, Fin.sum_univ_two]; norm_num [a, ub]
  have hdot : dotProduct a y = 0 := by rw [dotProduct, Fin.sum_univ_two]; norm_num [a, y]
  exact ⟨hy, hmin, hmax, hdot, hlc, huc⟩

/-- Concrete two-dimensional convex-hull membership and upper-chord tightness witness on
`a = (1, 1)`, `lb = (0, -3)`, `ub = (2, 1)`, `b = 0`, `c = 1`, `y = (2, -2)`: the midpoint
`((2, -2), 1 / 2)` belongs to `convexHull ℝ (graphOnBox a lb ub (satLin 0 1))`, and every point
`(y, w)` in that convex hull satisfies `w ≤ 1 / 2`. -/
theorem satLin_twoDim_midpoint_mem_convexHull :
    let a : Fin 2 → ℝ := ![1, 1]; let lb : Fin 2 → ℝ := ![0, -3]
    let ub : Fin 2 → ℝ := ![2, 1]; let y : Fin 2 → ℝ := ![2, -2]
    (y, (1 / 2 : ℝ)) ∈ convexHull ℝ (graphOnBox a lb ub (satLin 0 1)) ∧
      (∀ w : ℝ, (y, w) ∈ convexHull ℝ (graphOnBox a lb ub (satLin 0 1)) → w ≤ 1 / 2) := by
  intro a lb ub y
  obtain ⟨_, _, _, _, hlc, huc⟩ := twoDim_box_eval
  have hy₀ : (![2, -3] : Fin 2 → ℝ) ∈ box lb ub := fun i ↦ by fin_cases i <;> norm_num [lb, ub]
  have hy₁ : (![2, -1] : Fin 2 → ℝ) ∈ box lb ub := fun i ↦ by fin_cases i <;> norm_num [lb, ub]
  have hcomb : (1 - (1 / 2 : ℝ)) • (![2, -3] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![2, -1] = y := by
    ext i; fin_cases i <;> norm_num [y]
  have hd0 : dotProduct a (![2, -3] : Fin 2 → ℝ) = -1 := by
    rw [dotProduct, Fin.sum_univ_two]; norm_num [a]
  have hd1 : dotProduct a (![2, -1] : Fin 2 → ℝ) = 1 := by
    rw [dotProduct, Fin.sum_univ_two]; norm_num [a]
  have hw_eq : (1 - (1 / 2 : ℝ)) * satLin 0 1 (dotProduct a (![2, -3] : Fin 2 → ℝ)) +
      (1 / 2 : ℝ) * satLin 0 1 (dotProduct a (![2, -1] : Fin 2 → ℝ)) = 1 / 2 := by
    rw [hd0, hd1, satLin_of_le_left (by norm_num) (by norm_num), satLin_of_right_le le_rfl]
    norm_num
  refine ⟨mem_convexHull_graphOnBox_of_split hy₀ hy₁ (by norm_num) (by norm_num) hcomb hw_eq, ?_⟩
  intro w hw
  have hpoly := convexHull_graphOnBox_satLin_subset a lb ub (by norm_num : (0 : ℝ) < 1) hw
  have hupp := ((isSatLinHullPolytope_iff a lb ub 0 1 y w).mp hpoly).2.1
  have hI : subsetLowerBound a lb ub ({1} : Finset (Fin 2)) = -1 := by
    rw [subsetLowerBound_def, hlc, huc, show ({1} : Finset (Fin 2))ᶜ = {0} by decide,
      Finset.sum_singleton, Finset.sum_singleton]
    norm_num [a, lb, ub]
  have h4 := ((isSatLinUpperEnvelope_iff a lb ub 0 1 y w).mp hupp).2.2.2.1 {1} (by linarith)
  rw [hI, Finset.sum_singleton, hlc] at h4; norm_num [a, lb, y] at h4; linarith

/-- Cut-separation sharpness witness on the same two-dimensional instance: at `y = (2, -2)`, the
value `w = 3 / 5` satisfies the box constraints, `[0, 1]` bounds, global chord inequalities
(`I = Finset.univ`), all `(I, o)` cuts, and the full lower envelope, yet violates the subset
chord cut `I = {1}` (`1 / 2 < 3 / 5`) and therefore does not lie in `IsSatLinHullPolytope` or
`convexHull ℝ (graphOnBox a lb ub (satLin 0 1))`. -/
theorem satLin_twoDim_cut_separation_witness :
    let a : Fin 2 → ℝ := ![1, 1]; let lb : Fin 2 → ℝ := ![0, -3]
    let ub : Fin 2 → ℝ := ![2, 1]; let y : Fin 2 → ℝ := ![2, -2]; let w : ℝ := 3 / 5
    y ∈ box lb ub ∧ (0 ≤ w ∧ w ≤ 1) ∧
      (w ≤ 0 + ((1 - 0) / (1 - boxMin a lb ub)) *
        ∑ i : Fin 2, a i * (y i - lowerCorner a lb ub i)) ∧
      (∀ I : Finset (Fin 2), ∀ o : Fin 2, o ∉ I → 0 ≤ subsetLowerBound a lb ub I →
        subsetLowerBound a lb ub (insert o I) < 0 →
        w ≤ 0 + ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
          ((subsetLowerBound a lb ub I - 0) / (upperCorner a lb ub o - lowerCorner a lb ub o)) *
            (y o - lowerCorner a lb ub o)) ∧
      IsSatLinLowerEnvelope a lb ub 0 1 y w ∧
      ¬ IsSatLinHullPolytope a lb ub 0 1 y w ∧
      (y, w) ∉ convexHull ℝ (graphOnBox a lb ub (satLin 0 1)) := by
  intro a lb ub y w
  obtain ⟨hy, hmin, _, _, hlc, huc⟩ := twoDim_box_eval
  have hglob : w ≤ 0 + ((1 - 0) / (1 - boxMin a lb ub)) *
      ∑ i : Fin 2, a i * (y i - lowerCorner a lb ub i) := by
    rw [hmin, hlc, Fin.sum_univ_two]; norm_num [a, lb, y, w]
  have hcuts : ∀ I : Finset (Fin 2), ∀ o : Fin 2, o ∉ I → 0 ≤ subsetLowerBound a lb ub I →
      subsetLowerBound a lb ub (insert o I) < 0 →
      w ≤ 0 + ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
        ((subsetLowerBound a lb ub I - 0) / (upperCorner a lb ub o - lowerCorner a lb ub o)) *
          (y o - lowerCorner a lb ub o) := by
    intro I o ho hge hlt
    rw [subsetLowerBound_def, hlc, huc] at hge hlt ⊢
    by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
    · have hI : I = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦ by
        fin_cases i <;> assumption
      subst hI; simp at ho
    · have hI : I = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      have ho1 : o = 1 := by fin_cases o <;> simp_all
      subst hI; subst ho1
      rw [show ({0} : Finset (Fin 2))ᶜ = {1} by decide] at hge ⊢
      simp only [Finset.sum_singleton] at hge ⊢; norm_num [a, lb, ub, y, w] at hge ⊢
    · have hI : I = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hI; rw [show ({1} : Finset (Fin 2))ᶜ = {0} by decide, Finset.sum_singleton,
        Finset.sum_singleton] at hge; norm_num [a, lb, ub] at hge
    · have hI : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i ↦ by
        fin_cases i <;> assumption
      subst hI
      have ho_cases : o = 0 ∨ o = 1 := by fin_cases o <;> simp
      rcases ho_cases with rfl | rfl
      · rw [show insert (0 : Fin 2) ∅ = ({0} : Finset (Fin 2)) by simp,
          show ({0} : Finset (Fin 2))ᶜ = {1} by decide, Finset.sum_singleton,
          Finset.sum_singleton] at hlt; norm_num [a, lb, ub] at hlt
      · have hcompl : (∅ : Finset (Fin 2))ᶜ = {0, 1} := by decide
        have hpair : ∑ i ∈ ({0, 1} : Finset (Fin 2)), a i * ![2, 1] i =
            a 0 * ![2, 1] 0 + a 1 * ![2, 1] 1 := Finset.sum_pair (by decide)
        rw [hcompl, Finset.sum_empty, hpair] at hge; norm_num [a, lb, ub] at hge
        rw [hcompl, Finset.sum_empty, Finset.sum_empty, hpair]; norm_num [a, lb, ub, y, w]
  have hlow : IsSatLinLowerEnvelope a lb ub 0 1 y w := by
    have hpoly := convexHull_graphOnBox_satLin_subset a lb ub (by norm_num : (0 : ℝ) < 1)
      satLin_twoDim_midpoint_mem_convexHull.1
    exact isSatLinLowerEnvelope_mono ((isSatLinHullPolytope_iff a lb ub 0 1 y _).mp hpoly).2.2
      (by norm_num [w])
  have hnot_poly : ¬ IsSatLinHullPolytope a lb ub 0 1 y w := fun hp ↦ by
    have hle := satLin_twoDim_midpoint_mem_convexHull.2 w
      ((mem_convexHull_graphOnBox_satLin_iff a lb ub (by norm_num : (0 : ℝ) < 1) (y, w)).mpr hp)
    norm_num [w] at hle
  exact ⟨hy, ⟨by norm_num [w], by norm_num [w]⟩, hglob, hcuts, hlow, hnot_poly, fun hm ↦
    hnot_poly (convexHull_graphOnBox_satLin_subset a lb ub (by norm_num : (0 : ℝ) < 1) hm)⟩

/-- Non-vacuity witness for the big-$M$ formulation on the two-dimensional instance across all
three piecewise branches (`dotProduct = -1 < 0`, `dotProduct = 0 ∈ [0, 1]`, and
`dotProduct = 2 > 1`). -/
theorem satLin_twoDim_bigM_witness :
    let a : Fin 2 → ℝ := ![1, 1]
    IsSatLinBigM a 0 1 (-3) 3 ![0, -1] 0 0 1 ∧ IsSatLinBigM a 0 1 (-3) 3 ![2, -2] 0 0 0 ∧
      IsSatLinBigM a 0 1 (-3) 3 ![1, 1] 1 1 0 ∧
      ¬ ∃ ω ζ : ℝ, IsSatLinBigM a 0 1 (-3) 3 ![2, -2] (1 / 2) ω ζ := by
  intro a
  have hd1 : dotProduct a ![0, -1] = -1 := by rw [dotProduct, Fin.sum_univ_two]; norm_num [a]
  have hd2 : dotProduct a ![2, -2] = 0 := by rw [dotProduct, Fin.sum_univ_two]; norm_num [a]
  have hd3 : dotProduct a ![1, 1] = 2 := by rw [dotProduct, Fin.sum_univ_two]; norm_num [a]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isSatLinBigM_iff, hd1]; exact ⟨Or.inl rfl, Or.inr rfl, by norm_num⟩
  · rw [isSatLinBigM_iff, hd2]; exact ⟨Or.inl rfl, Or.inl rfl, by norm_num⟩
  · rw [isSatLinBigM_iff, hd3]; exact ⟨Or.inr rfl, Or.inl rfl, by norm_num⟩
  · rw [exists_isSatLinBigM_iff (by norm_num : (0 : ℝ) < 1) (by norm_num) (by norm_num)
      (by rw [hd2]; norm_num) (by rw [hd2]; norm_num), hd2, satLin_of_mem_Icc le_rfl (by norm_num)]
    norm_num

end Witnesses

end Optimization
