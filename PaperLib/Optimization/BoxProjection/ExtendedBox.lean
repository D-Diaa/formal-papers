module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Extended-Real Hyperrectangle Projections in Euclidean Space

Euclidean metric projection onto extended-real coordinate hyperrectangles
$\Omega = \{x \in \mathbb{R}^\iota : l_i \le x_i \le u_i\}$ with bounds
$l, u : \iota \to \overline{\mathbb{R}}$ permitting finite, half-infinite, and unbounded
coordinates:

1. **Extended scalar intervals and hyperrectangles**: `BoxProjection.IsExtendedBox`,
   `BoxProjection.IsStrictExtendedBox`, `BoxProjection.extendedScalarInterval`, and
   `BoxProjection.extendedBox`, with nonemptiness characterizations, convexity, closedness, and
   completeness in `EuclideanSpace ℝ ι`.
2. **Coordinatewise and Euclidean box projections**: `BoxProjection.extendedScalarBoxProj` and
   `BoxProjection.extendedEuclideanBoxProj`, exact positive-part (`max · 0`) and `Set.projIcc`
   identities, identification with `GameTheory.hilbertProjection` and
   `GameTheory.IsVariationalInequalitySol`, firm non-expansiveness, and global `1`-Lipschitz
   continuity.
3. **Interior smoothness and boundary nondifferentiability**: local identity and $C^\infty$
   regularity on the open interior $\{x : \forall i, l_i < x_i < u_i\}$ with Fréchet derivative
   `ContinuousLinearMap.id`, contrasted with failure of differentiability at every active finite
   boundary coordinate.
4. **Mixed-bound three-dimensional witnesses**: concrete positive and negative witnesses on
   `EuclideanSpace ℝ (Fin 3)` combining finite, half-infinite $[0, \infty)$, and unbounded
   $(-\infty, \infty)$ coordinates.

## Main declarations

- `BoxProjection.IsExtendedBox`, `BoxProjection.IsStrictExtendedBox`,
  `BoxProjection.IsStrictExtendedBox.isExtendedBox`, `BoxProjection.extendedScalarInterval`,
  `BoxProjection.extendedBox`, `BoxProjection.convex_extendedBox`,
  `BoxProjection.isClosed_extendedBox`, `BoxProjection.isComplete_extendedBox`,
  `BoxProjection.nonempty_extendedBox_iff`.
- `BoxProjection.extendedScalarBoxProj`, `BoxProjection.extendedScalarBoxProj_coe_top_eq_add_max`,
  `BoxProjection.extendedScalarBoxProj_bot_coe_eq_sub_max`,
  `BoxProjection.extendedScalarBoxProj_coe_coe_eq_add_max_sub_max`,
  `BoxProjection.extendedScalarBoxProj_coe_coe_eq_projIcc`,
  `BoxProjection.extendedEuclideanBoxProj`, `BoxProjection.extendedEuclideanBoxProj_mem`,
  `BoxProjection.extendedEuclideanBoxProj_eq_self`, `BoxProjection.extendedEuclideanBoxProj_idem`,
  `BoxProjection.extendedEuclideanBoxProj_eq_hilbertProjection`,
  `BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj`,
  `BoxProjection.norm_extendedEuclideanBoxProj_sub_sq_le_inner`,
  `BoxProjection.lipschitzWith_one_extendedEuclideanBoxProj`.
- `BoxProjection.contDiffOn_extendedEuclideanBoxProj_interior`,
  `BoxProjection.fderiv_extendedEuclideanBoxProj_of_strict`,
  `BoxProjection.not_differentiableAt_max_zero_zero`,
  `BoxProjection.not_differentiableAt_extendedScalarBoxProj_left`,
  `BoxProjection.not_differentiableAt_extendedScalarBoxProj_right`,
  `BoxProjection.not_differentiableAt_extendedEuclideanBoxProj_of_active_bound`.
- `BoxProjection.exists_isExtendedBox_fin3`, `BoxProjection.exists_not_isExtendedBox_fin3`,
  `BoxProjection.exists_isStrictExtendedBox_fin3`,
  `BoxProjection.exists_not_isStrictExtendedBox_fin3`,
  `BoxProjection.extendedEuclideanBoxProj_fin3_mixed_witness`,
  `BoxProjection.not_differentiableAt_extendedEuclideanBoxProj_fin3_mixed`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace BoxProjection

/-! ### Extended Scalar Intervals and Coordinate Hyperrectangles -/

section ExtendedBoxSets

variable {ι : Type*}

/-- Non-degenerate extended-real box condition: every coordinate satisfies `l i ≤ u i` with
`l i ≠ ⊤` and `u i ≠ ⊥`, guaranteeing a nonempty real interval in every coordinate. -/
def IsExtendedBox (l u : ι → EReal) : Prop :=
  ∀ i, l i ≤ u i ∧ l i ≠ ⊤ ∧ u i ≠ ⊥

theorem isExtendedBox_def (l u : ι → EReal) :
    IsExtendedBox l u = ∀ i, l i ≤ u i ∧ l i ≠ ⊤ ∧ u i ≠ ⊥ := rfl

@[simp, grind =]
theorem isExtendedBox_iff {l u : ι → EReal} :
    IsExtendedBox l u ↔ ∀ i, l i ≤ u i ∧ l i ≠ ⊤ ∧ u i ≠ ⊥ := Iff.rfl

/-- Strict extended-real box condition: every coordinate satisfies `l i < u i`. -/
def IsStrictExtendedBox (l u : ι → EReal) : Prop :=
  ∀ i, l i < u i

theorem isStrictExtendedBox_def (l u : ι → EReal) :
    IsStrictExtendedBox l u = ∀ i, l i < u i := rfl

@[simp, grind =]
theorem isStrictExtendedBox_iff {l u : ι → EReal} :
    IsStrictExtendedBox l u ↔ ∀ i, l i < u i := Iff.rfl

/-- Every strict extended box is an extended box, since `l i < u i` automatically excludes
`l i = ⊤` and `u i = ⊥`. -/
theorem IsStrictExtendedBox.isExtendedBox {l u : ι → EReal} (h : IsStrictExtendedBox l u) :
    IsExtendedBox l u :=
  fun i ↦ ⟨(h i).le, fun htop ↦ not_top_lt (htop ▸ h i), fun hbot ↦ not_lt_bot (hbot ▸ h i)⟩

/-- Real scalar interval `{t : ℝ | a ≤ (t : EReal) ∧ (t : EReal) ≤ b}` cut out by extended-real
endpoints `a, b : EReal`. -/
def extendedScalarInterval (a b : EReal) : Set ℝ :=
  {t : ℝ | a ≤ (t : EReal) ∧ (t : EReal) ≤ b}

theorem extendedScalarInterval_def (a b : EReal) :
    extendedScalarInterval a b = {t : ℝ | a ≤ (t : EReal) ∧ (t : EReal) ≤ b} := rfl

@[simp, grind =]
theorem mem_extendedScalarInterval_iff {a b : EReal} {t : ℝ} :
    t ∈ extendedScalarInterval a b ↔ a ≤ (t : EReal) ∧ (t : EReal) ≤ b := Iff.rfl

/-- Identification of `extendedScalarInterval (r : EReal) (s : EReal)` with `Set.Icc r s`. -/
@[simp, grind =]
theorem extendedScalarInterval_coe_coe_eq_Icc (r s : ℝ) :
    extendedScalarInterval (r : EReal) (s : EReal) = Icc r s := by
  ext t; simp [EReal.coe_le_coe_iff]

/-- Identification of `extendedScalarInterval (r : EReal) ⊤` with `Set.Ici r`. -/
@[simp, grind =]
theorem extendedScalarInterval_coe_top_eq_Ici (r : ℝ) :
    extendedScalarInterval (r : EReal) ⊤ = Ici r := by
  ext t; simp [EReal.coe_le_coe_iff]

/-- Identification of `extendedScalarInterval ⊥ (s : EReal)` with `Set.Iic s`. -/
@[simp, grind =]
theorem extendedScalarInterval_bot_coe_eq_Iic (s : ℝ) :
    extendedScalarInterval ⊥ (s : EReal) = Iic s := by
  ext t; simp [EReal.coe_le_coe_iff]

/-- Identification of `extendedScalarInterval ⊥ ⊤` with `Set.univ`. -/
@[simp, grind =]
theorem extendedScalarInterval_bot_top_eq_univ :
    extendedScalarInterval ⊥ ⊤ = univ := by
  ext t; simp

/-- Nonemptiness characterization of `extendedScalarInterval a b`. -/
theorem nonempty_extendedScalarInterval_iff {a b : EReal} :
    (extendedScalarInterval a b).Nonempty ↔ a ≤ b ∧ a ≠ ⊤ ∧ b ≠ ⊥ := by
  constructor
  · rintro ⟨t, hat, htb⟩
    exact ⟨hat.trans htb, fun h ↦ EReal.coe_ne_top t (top_le_iff.mp (h ▸ hat)),
      fun h ↦ EReal.coe_ne_bot t (le_bot_iff.mp (h ▸ htb))⟩
  · rintro ⟨hab, ha, hb⟩
    cases a with
    | top => exact (ha rfl).elim
    | bot =>
      cases b with
      | bot => exact (hb rfl).elim
      | top => exact ⟨0, by simp⟩
      | coe s => exact ⟨s, by simp⟩
    | coe r =>
      cases b with
      | bot => exact (hb rfl).elim
      | top => exact ⟨r, by simp⟩
      | coe s => exact ⟨r, by simp [EReal.coe_le_coe_iff.mp hab]⟩

/-- Extended-real coordinate hyperrectangle `{x | ∀ i, x i ∈ extendedScalarInterval (l i) (u i)}`
in `EuclideanSpace ℝ ι`. -/
def extendedBox (l u : ι → EReal) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, x i ∈ extendedScalarInterval (l i) (u i)}

theorem extendedBox_def (l u : ι → EReal) :
    extendedBox l u = {x | ∀ i, x i ∈ extendedScalarInterval (l i) (u i)} := rfl

@[simp, grind =]
theorem mem_extendedBox_iff {l u : ι → EReal} {x : EuclideanSpace ℝ ι} :
    x ∈ extendedBox l u ↔ ∀ i, x i ∈ extendedScalarInterval (l i) (u i) := Iff.rfl

/-- Nonemptiness characterization of `extendedBox l u`: nonempty iff `IsExtendedBox l u`. -/
theorem nonempty_extendedBox_iff {l u : ι → EReal} :
    (extendedBox l u).Nonempty ↔ IsExtendedBox l u := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact nonempty_extendedScalarInterval_iff.mp ⟨x i, hx i⟩
  · intro h
    have hex : ∀ i, ∃ t : ℝ, t ∈ extendedScalarInterval (l i) (u i) :=
      fun i ↦ nonempty_extendedScalarInterval_iff.mpr (h i)
    choose x hx using hex
    exact ⟨WithLp.toLp 2 x, hx⟩

private lemma convex_extendedScalarInterval (a b : EReal) :
    Convex ℝ (extendedScalarInterval a b) := by
  cases a with
  | top =>
    have hempty : extendedScalarInterval ⊤ b = ∅ := by
      ext t; simp [EReal.coe_ne_top]
    rw [hempty]; exact convex_empty
  | bot =>
    cases b with
    | bot =>
      have hempty : extendedScalarInterval ⊥ ⊥ = ∅ := by
        ext t; simp [EReal.coe_ne_bot]
      rw [hempty]; exact convex_empty
    | top => rw [extendedScalarInterval_bot_top_eq_univ]; exact convex_univ
    | coe s => rw [extendedScalarInterval_bot_coe_eq_Iic]; exact convex_Iic s
  | coe r =>
    cases b with
    | bot =>
      have hempty : extendedScalarInterval (r : EReal) ⊥ = ∅ := by
        ext t; simp [EReal.coe_ne_bot]
      rw [hempty]; exact convex_empty
    | top => rw [extendedScalarInterval_coe_top_eq_Ici]; exact convex_Ici r
    | coe s => rw [extendedScalarInterval_coe_coe_eq_Icc]; exact convex_Icc r s

/-- Convexity of `extendedBox l u` in `EuclideanSpace ℝ ι`. -/
theorem convex_extendedBox (l u : ι → EReal) : Convex ℝ (extendedBox l u) :=
  fun _ hx _ hy _ _ hc₁ hc₂ hc i ↦
    convex_extendedScalarInterval (l i) (u i) (hx i) (hy i) hc₁ hc₂ hc

/-- Closedness of `extendedBox l u` in `EuclideanSpace ℝ ι`. -/
theorem isClosed_extendedBox [Finite ι] (l u : ι → EReal) : IsClosed (extendedBox l u) := by
  have := Fintype.ofFinite ι
  have heq : extendedBox l u =
      ⋂ i : ι, {x : EuclideanSpace ℝ ι | l i ≤ (x i : EReal)} ∩
        {x : EuclideanSpace ℝ ι | (x i : EReal) ≤ u i} := by
    ext x; simp
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ (x i : EReal)) :=
    continuous_coe_real_ereal.comp (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

/-- Completeness of `extendedBox l u` in `EuclideanSpace ℝ ι`. -/
theorem isComplete_extendedBox [Finite ι] (l u : ι → EReal) : IsComplete (extendedBox l u) :=
  (isClosed_extendedBox l u).isComplete

end ExtendedBoxSets

/-! ### Extended Scalar and Euclidean Box Projections -/

section ExtendedBoxProjection

/-- Scalar projection onto the extended-real interval `[a, b]` (`0` on degenerate intervals with
`a = ⊤` or `b = ⊥`). -/
def extendedScalarBoxProj (a b : EReal) (t : ℝ) : ℝ :=
  match a, b with
  | ⊥, ⊤ => t
  | (r : ℝ), ⊤ => max t r
  | ⊥, (s : ℝ) => min t s
  | (r : ℝ), (s : ℝ) => max (min t s) r
  | ⊤, _ => 0
  | _, ⊥ => 0

theorem extendedScalarBoxProj_def (a b : EReal) (t : ℝ) :
    extendedScalarBoxProj a b t =
      match a, b with
      | ⊥, ⊤ => t
      | (r : ℝ), ⊤ => max t r
      | ⊥, (s : ℝ) => min t s
      | (r : ℝ), (s : ℝ) => max (min t s) r
      | ⊤, _ => 0
      | _, ⊥ => 0 := rfl

@[simp, grind =]
theorem extendedScalarBoxProj_bot_top (t : ℝ) : extendedScalarBoxProj ⊥ ⊤ t = t := rfl

@[simp, grind =]
theorem extendedScalarBoxProj_coe_top (r t : ℝ) :
    extendedScalarBoxProj (r : EReal) ⊤ t = max t r := rfl

@[simp, grind =]
theorem extendedScalarBoxProj_bot_coe (s t : ℝ) :
    extendedScalarBoxProj ⊥ (s : EReal) t = min t s := rfl

@[simp, grind =]
theorem extendedScalarBoxProj_coe_coe (r s t : ℝ) :
    extendedScalarBoxProj (r : EReal) (s : EReal) t = max (min t s) r := rfl

@[simp, grind =]
theorem extendedScalarBoxProj_zero_top (t : ℝ) :
    extendedScalarBoxProj 0 ⊤ t = max t 0 := rfl

@[simp, grind =]
theorem extendedScalarBoxProj_top (b : EReal) (t : ℝ) :
    extendedScalarBoxProj ⊤ b t = 0 := by
  cases b <;> rfl

@[simp, grind =]
theorem extendedScalarBoxProj_bot (a : EReal) (t : ℝ) :
    extendedScalarBoxProj a ⊥ t = 0 := by
  cases a <;> rfl

/-- Positive-part decomposition of the lower-bounded ray projection `[r, ∞)`. -/
theorem extendedScalarBoxProj_coe_top_eq_add_max (r t : ℝ) :
    extendedScalarBoxProj (r : EReal) ⊤ t = r + max (t - r) 0 := by
  simp only [extendedScalarBoxProj_coe_top]
  rcases le_total r t with h | h
  · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring

/-- Positive-part decomposition of the upper-bounded ray projection `(-∞, s]`. -/
theorem extendedScalarBoxProj_bot_coe_eq_sub_max (s t : ℝ) :
    extendedScalarBoxProj ⊥ (s : EReal) t = s - max (s - t) 0 := by
  simp only [extendedScalarBoxProj_bot_coe]
  rcases le_total t s with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring

/-- Exact two-term positive-part decomposition of the compact interval projection `[r, s]` for
`r ≤ s`: `extendedScalarBoxProj r s t = r + max (t - r) 0 - max (t - s) 0`. -/
theorem extendedScalarBoxProj_coe_coe_eq_add_max_sub_max {r s : ℝ} (h : r ≤ s) (t : ℝ) :
    extendedScalarBoxProj (r : EReal) (s : EReal) t = r + max (t - r) 0 - max (t - s) 0 := by
  simp only [extendedScalarBoxProj_coe_coe]
  rcases le_total t r with htr | htr
  · rw [min_eq_left (htr.trans h), max_eq_right htr, max_eq_right (sub_nonpos.mpr htr),
      max_eq_right (sub_nonpos.mpr (htr.trans h))]
    ring
  · rcases le_total t s with hts | hts
    · rw [min_eq_left hts, max_eq_left htr, max_eq_left (sub_nonneg.mpr htr),
        max_eq_right (sub_nonpos.mpr hts)]
      ring
    · rw [min_eq_right hts, max_eq_left h, max_eq_left (sub_nonneg.mpr htr),
        max_eq_left (sub_nonneg.mpr hts)]
      ring

/-- Identification of `extendedScalarBoxProj (r : EReal) (s : EReal) t` with `Set.projIcc r s h t`
for `r ≤ s`. -/
theorem extendedScalarBoxProj_coe_coe_eq_projIcc {r s : ℝ} (h : r ≤ s) (t : ℝ) :
    extendedScalarBoxProj (r : EReal) (s : EReal) t = (Set.projIcc r s h t : ℝ) := by
  rw [extendedScalarBoxProj_coe_coe, Set.coe_projIcc, max_comm, min_comm]

/-- Membership of `extendedScalarBoxProj a b t` in `extendedScalarInterval a b` whenever
`a ≤ b`, `a ≠ ⊤`, and `b ≠ ⊥`. -/
theorem extendedScalarBoxProj_mem {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊤) (hb : b ≠ ⊥) (t : ℝ) :
    extendedScalarBoxProj a b t ∈ extendedScalarInterval a b := by
  cases a with
  | top => exact (ha rfl).elim
  | bot =>
    cases b with
    | bot => exact (hb rfl).elim
    | top => simp
    | coe s => simp
  | coe r =>
    cases b with
    | bot => exact (hb rfl).elim
    | top => simp
    | coe s =>
      have hrs : r ≤ s := EReal.coe_le_coe_iff.mp hab
      simp [max_le_iff, hrs]

/-- Points inside `extendedScalarInterval a b` are fixed by `extendedScalarBoxProj a b`. -/
@[simp]
theorem extendedScalarBoxProj_eq_self {a b : EReal} {t : ℝ}
    (ht : t ∈ extendedScalarInterval a b) : extendedScalarBoxProj a b t = t := by
  cases a with
  | top => exact (EReal.coe_ne_top t (top_le_iff.mp ht.1)).elim
  | bot =>
    cases b with
    | bot => exact (EReal.coe_ne_bot t (le_bot_iff.mp ht.2)).elim
    | top => rfl
    | coe s => exact min_eq_left (EReal.coe_le_coe_iff.mp ht.2)
  | coe r =>
    cases b with
    | bot => exact (EReal.coe_ne_bot t (le_bot_iff.mp ht.2)).elim
    | top => exact max_eq_left (EReal.coe_le_coe_iff.mp ht.1)
    | coe s =>
      rw [extendedScalarBoxProj_coe_coe, min_eq_left (EReal.coe_le_coe_iff.mp ht.2),
        max_eq_left (EReal.coe_le_coe_iff.mp ht.1)]

private lemma extendedScalarBoxProj_vi {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊤) (hb : b ≠ ⊥)
    (t : ℝ) {y : ℝ} (hy : y ∈ extendedScalarInterval a b) :
    (t - extendedScalarBoxProj a b t) * (y - extendedScalarBoxProj a b t) ≤ 0 := by
  cases a with
  | top => exact (ha rfl).elim
  | bot =>
    cases b with
    | bot => exact (hb rfl).elim
    | top => simp
    | coe s =>
      have hys : y ≤ s := EReal.coe_le_coe_iff.mp hy.2
      simp only [extendedScalarBoxProj_bot_coe]
      rcases le_total t s with hts | hts
      · rw [min_eq_left hts, sub_self, zero_mul]
      · rw [min_eq_right hts]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hts) (sub_nonpos.mpr hys)
  | coe r =>
    cases b with
    | bot => exact (hb rfl).elim
    | top =>
      have hry : r ≤ y := EReal.coe_le_coe_iff.mp hy.1
      simp only [extendedScalarBoxProj_coe_top]
      rcases le_total t r with htr | htr
      · rw [max_eq_right htr]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htr) (sub_nonneg.mpr hry)
      · rw [max_eq_left htr, sub_self, zero_mul]
    | coe s =>
      have hrs : r ≤ s := EReal.coe_le_coe_iff.mp hab
      have hry : r ≤ y := EReal.coe_le_coe_iff.mp hy.1
      have hys : y ≤ s := EReal.coe_le_coe_iff.mp hy.2
      simp only [extendedScalarBoxProj_coe_coe]
      rcases le_total t r with htr | htr
      · rw [min_eq_left (htr.trans hrs), max_eq_right htr]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htr) (sub_nonneg.mpr hry)
      · rcases le_total t s with hts | hts
        · rw [min_eq_left hts, max_eq_left htr, sub_self, zero_mul]
        · rw [min_eq_right hts, max_eq_left hrs]
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hts) (sub_nonpos.mpr hys)

/-- Unconditional `1`-Lipschitz non-expansiveness of `extendedScalarBoxProj a b` on `ℝ`. -/
theorem abs_extendedScalarBoxProj_sub_le (a b : EReal) (t₁ t₂ : ℝ) :
    |extendedScalarBoxProj a b t₁ - extendedScalarBoxProj a b t₂| ≤ |t₁ - t₂| := by
  cases a with
  | top => simp
  | bot =>
    cases b with
    | bot => simp
    | top => simp
    | coe s =>
      exact (abs_min_sub_min_le_max t₁ s t₂ s).trans_eq
        (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)])
  | coe r =>
    cases b with
    | bot => simp
    | top =>
      exact (abs_max_sub_max_le_max t₁ r t₂ r).trans_eq
        (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)])
    | coe s =>
      have h1 := (abs_max_sub_max_le_max (min t₁ s) r (min t₂ s) r).trans_eq
        (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)])
      have h2 := (abs_min_sub_min_le_max t₁ s t₂ s).trans_eq
        (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)])
      exact h1.trans h2

section EuclideanProj

variable {ι : Type*}

/-- Coordinatewise Euclidean projection onto the extended-real box `extendedBox l u` in
`EuclideanSpace ℝ ι`. -/
def extendedEuclideanBoxProj (l u : ι → EReal) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ extendedScalarBoxProj (l i) (u i) (x i)

theorem extendedEuclideanBoxProj_def (l u : ι → EReal) (x : EuclideanSpace ℝ ι) :
    extendedEuclideanBoxProj l u x =
      WithLp.toLp 2 fun i ↦ extendedScalarBoxProj (l i) (u i) (x i) := rfl

@[simp, grind =]
theorem extendedEuclideanBoxProj_apply (l u : ι → EReal) (x : EuclideanSpace ℝ ι) (i : ι) :
    extendedEuclideanBoxProj l u x i = extendedScalarBoxProj (l i) (u i) (x i) := rfl

/-- Under `IsExtendedBox l u`, `extendedEuclideanBoxProj l u x` belongs to `extendedBox l u`. -/
theorem extendedEuclideanBoxProj_mem {l u : ι → EReal} (h : IsExtendedBox l u)
    (x : EuclideanSpace ℝ ι) : extendedEuclideanBoxProj l u x ∈ extendedBox l u :=
  fun i ↦ extendedScalarBoxProj_mem (h i).1 (h i).2.1 (h i).2.2 (x i)

/-- Every point of `extendedBox l u` is fixed by `extendedEuclideanBoxProj l u`. -/
@[simp]
theorem extendedEuclideanBoxProj_eq_self {l u : ι → EReal} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ extendedBox l u) : extendedEuclideanBoxProj l u x = x := by
  ext i; exact extendedScalarBoxProj_eq_self (hx i)

/-- Idempotence of `extendedEuclideanBoxProj l u` on any extended box. -/
theorem extendedEuclideanBoxProj_idem {l u : ι → EReal} (h : IsExtendedBox l u)
    (x : EuclideanSpace ℝ ι) :
    extendedEuclideanBoxProj l u (extendedEuclideanBoxProj l u x) =
      extendedEuclideanBoxProj l u x :=
  extendedEuclideanBoxProj_eq_self (extendedEuclideanBoxProj_mem h x)

variable [Fintype ι]

private lemma inner_extendedEuclideanBoxProj_le_zero {l u : ι → EReal} (h : IsExtendedBox l u)
    (x : EuclideanSpace ℝ ι) {y : EuclideanSpace ℝ ι} (hy : y ∈ extendedBox l u) :
    inner ℝ (x - extendedEuclideanBoxProj l u x) (y - extendedEuclideanBoxProj l u x) ≤ 0 := by
  simp only [PiLp.inner_apply, PiLp.sub_apply, extendedEuclideanBoxProj_apply,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [mul_comm]
  exact extendedScalarBoxProj_vi (h i).1 (h i).2.1 (h i).2.2 (x i) (hy i)

/-- Identification of `extendedEuclideanBoxProj l u` with `GameTheory.hilbertProjection` onto
`extendedBox l u`. -/
theorem extendedEuclideanBoxProj_eq_hilbertProjection {l u : ι → EReal} (h : IsExtendedBox l u)
    (x : EuclideanSpace ℝ ι) :
    extendedEuclideanBoxProj l u x =
      GameTheory.hilbertProjection (extendedBox l u) (nonempty_extendedBox_iff.mpr h)
        (isComplete_extendedBox l u) (convex_extendedBox l u) x :=
  (GameTheory.eq_hilbertProjection_iff (nonempty_extendedBox_iff.mpr h)
    (isComplete_extendedBox l u) (convex_extendedBox l u)).mpr
    ⟨extendedEuclideanBoxProj_mem h x,
      fun _ hy ↦ inner_extendedEuclideanBoxProj_le_zero h x hy⟩

/-- `extendedEuclideanBoxProj l u x` solves the Stampacchia variational inequality on
`extendedBox l u` for `y ↦ y - x`. -/
theorem isVariationalInequalitySol_extendedEuclideanBoxProj {l u : ι → EReal}
    (h : IsExtendedBox l u) (x : EuclideanSpace ℝ ι) :
    GameTheory.IsVariationalInequalitySol (extendedBox l u) (fun y ↦ y - x)
      (extendedEuclideanBoxProj l u x) := by
  refine ⟨extendedEuclideanBoxProj_mem h x, fun y hy ↦ ?_⟩
  have hle := inner_extendedEuclideanBoxProj_le_zero h x hy
  dsimp only
  rwa [show extendedEuclideanBoxProj l u x - x = -(x - extendedEuclideanBoxProj l u x) by abel,
    inner_neg_left, neg_nonneg]

/-- Firm non-expansiveness of `extendedEuclideanBoxProj l u`:
`‖P x - P y‖ ^ 2 ≤ inner ℝ (x - y) (P x - P y)`. -/
theorem norm_extendedEuclideanBoxProj_sub_sq_le_inner {l u : ι → EReal} (h : IsExtendedBox l u)
    (x y : EuclideanSpace ℝ ι) :
    ‖extendedEuclideanBoxProj l u x - extendedEuclideanBoxProj l u y‖ ^ 2 ≤
      inner ℝ (x - y) (extendedEuclideanBoxProj l u x - extendedEuclideanBoxProj l u y) := by
  rw [extendedEuclideanBoxProj_eq_hilbertProjection h x,
    extendedEuclideanBoxProj_eq_hilbertProjection h y]
  exact GameTheory.norm_hilbertProjection_sub_sq_le_inner (nonempty_extendedBox_iff.mpr h)
    (isComplete_extendedBox l u) (convex_extendedBox l u) x y

/-- Global `1`-Lipschitz continuity of `extendedEuclideanBoxProj l u` in `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_one_extendedEuclideanBoxProj (l u : ι → EReal) :
    LipschitzWith 1 (extendedEuclideanBoxProj l u) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
    (abs_extendedScalarBoxProj_sub_le (l i) (u i) (x i) (y i)) 2

/-- Norm non-expansiveness of `extendedEuclideanBoxProj l u`. -/
theorem norm_extendedEuclideanBoxProj_sub_le (l u : ι → EReal) (x y : EuclideanSpace ℝ ι) :
    ‖extendedEuclideanBoxProj l u x - extendedEuclideanBoxProj l u y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_extendedEuclideanBoxProj l u).dist_le_mul x y

end EuclideanProj

/-- Global continuity of `extendedEuclideanBoxProj l u` in `EuclideanSpace ℝ ι`. -/
theorem continuous_extendedEuclideanBoxProj {ι : Type*} [Finite ι] (l u : ι → EReal) :
    Continuous (extendedEuclideanBoxProj l u) := by
  have := Fintype.ofFinite ι
  exact (lipschitzWith_one_extendedEuclideanBoxProj l u).continuous

end ExtendedBoxProjection

/-! ### Interior Smoothness and Active-Boundary Nondifferentiability -/

section RegularityAndNondifferentiability

/-- Openness of the strict interior `{x | ∀ i, l i < x i ∧ x i < u i}` of an extended box in
`EuclideanSpace ℝ ι`. -/
theorem isOpen_strictExtendedBox {ι : Type*} [Finite ι] (l u : ι → EReal) :
    IsOpen {x : EuclideanSpace ℝ ι | ∀ i, l i < (x i : EReal) ∧ (x i : EReal) < u i} := by
  have := Fintype.ofFinite ι
  have heq : {x : EuclideanSpace ℝ ι | ∀ i, l i < (x i : EReal) ∧ (x i : EReal) < u i} =
      ⋂ i : ι, {x : EuclideanSpace ℝ ι | l i < (x i : EReal)} ∩
        {x : EuclideanSpace ℝ ι | (x i : EReal) < u i} := by
    ext x; simp
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ (x i : EReal)) :=
    continuous_coe_real_ereal.comp (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

/-- Near any strictly interior point `x` (`l i < x i < u i` for all `i`),
`extendedEuclideanBoxProj l u` agrees locally with the identity map. -/
theorem extendedEuclideanBoxProj_eventuallyEq_id_of_strict {ι : Type*} [Finite ι]
    {l u : ι → EReal} {x : EuclideanSpace ℝ ι}
    (hx : ∀ i, l i < (x i : EReal) ∧ (x i : EReal) < u i) :
    extendedEuclideanBoxProj l u =ᶠ[𝓝 x] id := by
  filter_upwards [(isOpen_strictExtendedBox l u).mem_nhds hx] with y hy
  exact extendedEuclideanBoxProj_eq_self fun i ↦ ⟨(hy i).1.le, (hy i).2.le⟩

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `extendedEuclideanBoxProj l u` on the strict open interior
`{x | ∀ i, l i < x i ∧ x i < u i}`. -/
theorem contDiffOn_extendedEuclideanBoxProj_interior {ι : Type*} [Fintype ι] (l u : ι → EReal) :
    ContDiffOn ℝ ⊤ (extendedEuclideanBoxProj l u)
      {x : EuclideanSpace ℝ ι | ∀ i, l i < (x i : EReal) ∧ (x i : EReal) < u i} := by
  refine (contDiffOn_id (n := ⊤)).congr fun x hx ↦ ?_
  exact extendedEuclideanBoxProj_eq_self fun i ↦ ⟨(hx i).1.le, (hx i).2.le⟩

/-- At any strictly interior point `x` of `extendedBox l u`, the Fréchet derivative of
`extendedEuclideanBoxProj l u` equals `ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)`. -/
theorem fderiv_extendedEuclideanBoxProj_of_strict {ι : Type*} [Finite ι] {l u : ι → EReal}
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, l i < (x i : EReal) ∧ (x i : EReal) < u i) :
    fderiv ℝ (extendedEuclideanBoxProj l u) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
  have := Fintype.ofFinite ι
  rw [(extendedEuclideanBoxProj_eventuallyEq_id_of_strict hx).fderiv_eq, fderiv_id]

/-- The positive-part map `t ↦ max t 0` is not differentiable at `0`. -/
theorem not_differentiableAt_max_zero_zero :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ max t 0) 0 := by
  intro hdiff
  have hlr := hasDerivAt_iff_tendsto_slope_left_right.mp hdiff.hasDerivAt
  have hleft : Tendsto (slope (fun t : ℝ ↦ max t 0) 0) (𝓝[<] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with t ht
    have ht' : t < 0 := ht
    simp [slope, max_eq_right ht'.le]
  have hright : Tendsto (slope (fun t : ℝ ↦ max t 0) 0) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht' : 0 < t := ht
    simp [slope, max_eq_left ht'.le, inv_mul_cancel₀ ht'.ne']
  have h0 : deriv (fun t : ℝ ↦ max t 0) 0 = 0 := tendsto_nhds_unique hlr.1 hleft
  have h1 : deriv (fun t : ℝ ↦ max t 0) 0 = 1 := tendsto_nhds_unique hlr.2 hright
  linarith

/-- `extendedScalarBoxProj a b` fails to be differentiable at a finite lower endpoint `a = r`
whenever `r < b`. -/
theorem not_differentiableAt_extendedScalarBoxProj_left {a b : EReal} {r : ℝ}
    (ha : a = (r : EReal)) (hrb : (r : EReal) < b) :
    ¬ DifferentiableAt ℝ (extendedScalarBoxProj a b) r := by
  subst ha
  intro hdiff
  apply not_differentiableAt_max_zero_zero
  have hcomp : DifferentiableAt ℝ (fun u : ℝ ↦ extendedScalarBoxProj (r : EReal) b (r + u) - r)
      (0 : ℝ) := by
    have hshift : DifferentiableAt ℝ (fun u : ℝ ↦ r + u) (0 : ℝ) :=
      (differentiableAt_const r).add differentiableAt_id
    have hdiff0 : DifferentiableAt ℝ (extendedScalarBoxProj (r : EReal) b) (r + (0 : ℝ)) := by
      simpa using hdiff
    exact (hdiff0.comp (0 : ℝ) hshift).sub (differentiableAt_const r)
  refine hcomp.congr_of_eventuallyEq ?_
  have hopen : IsOpen {u : ℝ | ((r + u : ℝ) : EReal) < b} :=
    isOpen_lt (continuous_coe_real_ereal.comp (continuous_const.add continuous_id)) continuous_const
  filter_upwards [hopen.mem_nhds (by simpa using hrb)] with u hu
  cases b with
  | bot => exact (not_lt_bot hrb).elim
  | top =>
    rw [extendedScalarBoxProj_coe_top_eq_add_max, add_sub_cancel_left, add_sub_cancel_left]
  | coe s =>
    have hus : r + u < s := EReal.coe_lt_coe_iff.mp hu
    have hrs : r ≤ s := (EReal.coe_lt_coe_iff.mp hrb).le
    rw [extendedScalarBoxProj_coe_coe_eq_add_max_sub_max hrs, add_sub_cancel_left,
      max_eq_right (sub_nonpos.mpr hus.le)]
    ring

/-- `extendedScalarBoxProj a b` fails to be differentiable at a finite upper endpoint `b = s`
whenever `a < s`. -/
theorem not_differentiableAt_extendedScalarBoxProj_right {a b : EReal} {s : ℝ}
    (hb : b = (s : EReal)) (has : a < (s : EReal)) :
    ¬ DifferentiableAt ℝ (extendedScalarBoxProj a b) s := by
  subst hb
  intro hdiff
  apply not_differentiableAt_max_zero_zero
  have hcomp : DifferentiableAt ℝ (fun u : ℝ ↦ s - extendedScalarBoxProj a (s : EReal) (s - u))
      (0 : ℝ) := by
    have hshift : DifferentiableAt ℝ (fun u : ℝ ↦ s - u) (0 : ℝ) :=
      (differentiableAt_const s).sub differentiableAt_id
    have hdiff0 : DifferentiableAt ℝ (extendedScalarBoxProj a (s : EReal)) (s - (0 : ℝ)) := by
      simpa using hdiff
    exact (differentiableAt_const s).sub (hdiff0.comp (0 : ℝ) hshift)
  refine hcomp.congr_of_eventuallyEq ?_
  have hopen : IsOpen {u : ℝ | a < ((s - u : ℝ) : EReal)} :=
    isOpen_lt continuous_const (continuous_coe_real_ereal.comp (continuous_const.sub continuous_id))
  filter_upwards [hopen.mem_nhds (by simpa using has)] with u hu
  cases a with
  | top => exact (not_top_lt has).elim
  | bot =>
    rw [extendedScalarBoxProj_bot_coe_eq_sub_max, sub_sub_cancel, sub_sub_cancel]
  | coe r =>
    have hru : r < s - u := EReal.coe_lt_coe_iff.mp hu
    have hrs : r ≤ s := (EReal.coe_lt_coe_iff.mp has).le
    simp only [extendedScalarBoxProj_coe_coe]
    rcases le_total 0 u with hu0 | hu0
    · rw [min_eq_left (by linarith), max_eq_left hru.le, max_eq_left hu0]; ring
    · rw [min_eq_right (by linarith), max_eq_left hrs, max_eq_right hu0]; ring

/-- `extendedEuclideanBoxProj l u` is not differentiable at any point `x` having an active finite
boundary coordinate `i` with `l i < u i` and `x i = l i` or `x i = u i`. -/
theorem not_differentiableAt_extendedEuclideanBoxProj_of_active_bound {ι : Type*} [Finite ι]
    {l u : ι → EReal} {x : EuclideanSpace ℝ ι} {i : ι} (hlu : l i < u i)
    (hact : (x i : EReal) = l i ∨ (x i : EReal) = u i) :
    ¬ DifferentiableAt ℝ (extendedEuclideanBoxProj l u) x := by
  classical
  have := Fintype.ofFinite ι
  intro hdiff
  let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ x + (t - x i) • EuclideanSpace.single i (1 : ℝ)
  have hγ_at : γ (x i) = x := by simp [γ]
  have hγ_diff : DifferentiableAt ℝ γ (x i) := by
    fun_prop
  have hslice_eq : (fun t ↦ EuclideanSpace.proj (𝕜 := ℝ) i (extendedEuclideanBoxProj l u (γ t))) =
      extendedScalarBoxProj (l i) (u i) := by
    ext t
    simp [γ]
  have hslice_diff : DifferentiableAt ℝ (extendedScalarBoxProj (l i) (u i)) (x i) := by
    rw [← hslice_eq]
    have hproj : DifferentiableAt ℝ (EuclideanSpace.proj (𝕜 := ℝ) i)
        (extendedEuclideanBoxProj l u (γ (x i))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    exact hproj.comp (x i) ((hγ_at.symm ▸ hdiff).comp (x i) hγ_diff)
  rcases hact with hlow | hupp
  · exact not_differentiableAt_extendedScalarBoxProj_left hlow.symm (hlow ▸ hlu) hslice_diff
  · exact not_differentiableAt_extendedScalarBoxProj_right hupp.symm (hupp ▸ hlu) hslice_diff

end RegularityAndNondifferentiability

/-! ### Mixed-Bound Three-Dimensional Witnesses -/

section Witnesses

/-- Positive witness for `IsExtendedBox` on `Fin 3` combining a finite interval `[1, 4]`, a
half-infinite ray `[0, ∞)`, and the full line `(-∞, ∞)`. -/
theorem exists_isExtendedBox_fin3 :
    ∃ (l u : Fin 3 → EReal), IsExtendedBox l u ∧ (extendedBox l u).Nonempty := by
  refine ⟨![(1 : EReal), (0 : EReal), ⊥], ![(4 : EReal), ⊤, ⊤], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨by norm_cast; norm_num, EReal.coe_ne_top 1, EReal.coe_ne_bot 4⟩
    · exact ⟨le_top, EReal.coe_ne_top 0, top_ne_bot⟩
    · exact ⟨bot_le, bot_ne_top, top_ne_bot⟩
  · refine ⟨!₂[2, 3, -5], fun i ↦ ?_⟩
    fin_cases i
    · change ((1 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal) ∧ ((2 : ℝ) : EReal) ≤ ((4 : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; norm_num
    · change ((0 : ℝ) : EReal) ≤ ((3 : ℝ) : EReal) ∧ ((3 : ℝ) : EReal) ≤ ⊤
      exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), le_top⟩
    · exact ⟨bot_le, le_top⟩

/-- Negative witness for `IsExtendedBox` on `Fin 3` with inverted finite bounds on coordinate `0`.
-/
theorem exists_not_isExtendedBox_fin3 :
    ∃ (l u : Fin 3 → EReal), ¬ IsExtendedBox l u ∧ extendedBox l u = ∅ := by
  refine ⟨![(5 : EReal), (0 : EReal), ⊥], ![(2 : EReal), ⊤, ⊤], ?_, ?_⟩
  · intro h
    have h0 : ((5 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal) := (h 0).1
    rw [EReal.coe_le_coe_iff] at h0
    norm_num at h0
  · refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have h0 := hx 0
    change ((5 : ℝ) : EReal) ≤ (x 0 : EReal) ∧ (x 0 : EReal) ≤ ((2 : ℝ) : EReal) at h0
    rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff] at h0
    linarith

/-- Positive witness for `IsStrictExtendedBox` on `Fin 3` combining finite, half-infinite, and
unbounded coordinates. -/
theorem exists_isStrictExtendedBox_fin3 :
    ∃ (l u : Fin 3 → EReal), IsStrictExtendedBox l u := by
  refine ⟨![(1 : EReal), (0 : EReal), ⊥], ![(4 : EReal), ⊤, ⊤], fun i ↦ ?_⟩
  fin_cases i
  · change ((1 : ℝ) : EReal) < ((4 : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff]; norm_num
  · exact EReal.coe_lt_top 0
  · exact bot_lt_top

/-- Negative witness separating `IsExtendedBox` from `IsStrictExtendedBox` on `Fin 3` via a
singleton coordinate `l 0 = u 0 = 2`. -/
theorem exists_not_isStrictExtendedBox_fin3 :
    ∃ (l u : Fin 3 → EReal), IsExtendedBox l u ∧ ¬ IsStrictExtendedBox l u := by
  refine ⟨![(2 : EReal), (0 : EReal), ⊥], ![(2 : EReal), ⊤, ⊤], fun i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    · exact ⟨le_rfl, EReal.coe_ne_top 2, EReal.coe_ne_bot 2⟩
    · exact ⟨le_top, EReal.coe_ne_top 0, top_ne_bot⟩
    · exact ⟨bot_le, bot_ne_top, top_ne_bot⟩
  · exact lt_irrefl (2 : EReal) (h 0)

/-- Concrete mixed-box projection witness on `EuclideanSpace ℝ (Fin 3)` onto
`[1, 4] × [0, ∞) × (-∞, ∞)`. -/
theorem extendedEuclideanBoxProj_fin3_mixed_witness :
    extendedEuclideanBoxProj ![(1 : EReal), (0 : EReal), ⊥] ![(4 : EReal), ⊤, ⊤] !₂[7, -2, -5] =
      !₂[4, 0, -5] := by
  ext i
  fin_cases i
  · change extendedScalarBoxProj ((1 : ℝ) : EReal) ((4 : ℝ) : EReal) 7 = 4
    rw [extendedScalarBoxProj_coe_coe]; norm_num
  · change extendedScalarBoxProj ((0 : ℝ) : EReal) ⊤ (-2) = 0
    rw [extendedScalarBoxProj_coe_top]; norm_num
  · change extendedScalarBoxProj ⊥ ⊤ (-5) = -5
    rfl

/-- Nondifferentiability witness on the mixed box `[1, 4] × [0, ∞) × (-∞, ∞)` at the boundary
point `(2, 0, -5)` where coordinate `1` hits the lower ray endpoint `0`. -/
theorem not_differentiableAt_extendedEuclideanBoxProj_fin3_mixed :
    ¬ DifferentiableAt ℝ
      (extendedEuclideanBoxProj ![(1 : EReal), (0 : EReal), ⊥] ![(4 : EReal), ⊤, ⊤])
      !₂[2, 0, -5] :=
  not_differentiableAt_extendedEuclideanBoxProj_of_active_bound (i := (1 : Fin 3))
    (EReal.coe_lt_top 0) (Or.inl rfl)

end Witnesses

end BoxProjection

end
