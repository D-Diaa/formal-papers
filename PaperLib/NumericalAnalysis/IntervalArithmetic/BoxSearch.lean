module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multi-Dimensional Closed Hyper-Rectangles, Bisection Branch-and-Bound, and Affine Box Integrals

Exact closed coordinate hyper-rectangles (`PaperLib.NumericalAnalysis.RealBox`) in `Fin d → ℝ`,
longest-edge coordinate bisection with dyadic width decay, depth-bounded interval
branch-and-bound positivity verification (`PaperLib.NumericalAnalysis.RealBox.verifyGt`), and
closed-form box integrals of affine functions (`PaperLib.NumericalAnalysis.AffineBound`).

## Main declarations

- `PaperLib.NumericalAnalysis.RealBox`, `PaperLib.NumericalAnalysis.RealBox.mem`,
  `PaperLib.NumericalAnalysis.RealBox.mem_def`, `PaperLib.NumericalAnalysis.RealBox.mem_mk`,
  `PaperLib.NumericalAnalysis.RealBox.mem_iff_pi_Icc`, `PaperLib.NumericalAnalysis.RealBox.set`,
  `PaperLib.NumericalAnalysis.RealBox.mem_set_iff`,
  `PaperLib.NumericalAnalysis.RealBox.isCompact_set`,
  `PaperLib.NumericalAnalysis.RealBox.nonempty_set`, `PaperLib.NumericalAnalysis.RealBox.mid`,
  `PaperLib.NumericalAnalysis.RealBox.mid_apply`, `PaperLib.NumericalAnalysis.RealBox.mem_mid`,
  `PaperLib.NumericalAnalysis.RealBox.nonempty`, `PaperLib.NumericalAnalysis.RealBox.singleton`,
  `PaperLib.NumericalAnalysis.RealBox.mem_singleton_iff`,
  `PaperLib.NumericalAnalysis.RealBox.ofCenterRadius`,
  `PaperLib.NumericalAnalysis.RealBox.mem_ofCenterRadius_iff`,
  `PaperLib.NumericalAnalysis.RealBox.instPartialOrder`,
  `PaperLib.NumericalAnalysis.RealBox.le_def`, `PaperLib.NumericalAnalysis.RealBox.le_refl`,
  `PaperLib.NumericalAnalysis.RealBox.le_trans`, `PaperLib.NumericalAnalysis.RealBox.mem_of_le`,
  `PaperLib.NumericalAnalysis.RealBox.set_subset_of_le`,
  `PaperLib.NumericalAnalysis.RealBox.le_iff_set_subset`,
  `PaperLib.NumericalAnalysis.RealBox.volume`, `PaperLib.NumericalAnalysis.RealBox.volume_def`,
  `PaperLib.NumericalAnalysis.RealBox.volume_nonneg`,
  `PaperLib.NumericalAnalysis.RealBox.volume_pos_iff`,
  `PaperLib.NumericalAnalysis.RealBox.maxWidth`, `PaperLib.NumericalAnalysis.RealBox.maxWidth_def`,
  `PaperLib.NumericalAnalysis.RealBox.maxWidth_nonneg`,
  `PaperLib.NumericalAnalysis.RealBox.wid_le_maxWidth`,
  `PaperLib.NumericalAnalysis.RealBox.maxWidth_le_iff`,
  `PaperLib.NumericalAnalysis.RealBox.exists_wid_eq_maxWidth`,
  `PaperLib.NumericalAnalysis.RealBox.abs_sub_le_maxWidth`.
- `PaperLib.NumericalAnalysis.RealInterval.leftHalf`,
  `PaperLib.NumericalAnalysis.RealInterval.rightHalf`,
  `PaperLib.NumericalAnalysis.RealInterval.leftHalf_lo`,
  `PaperLib.NumericalAnalysis.RealInterval.leftHalf_hi`,
  `PaperLib.NumericalAnalysis.RealInterval.rightHalf_lo`,
  `PaperLib.NumericalAnalysis.RealInterval.rightHalf_hi`,
  `PaperLib.NumericalAnalysis.RealInterval.wid_leftHalf`,
  `PaperLib.NumericalAnalysis.RealInterval.wid_rightHalf`,
  `PaperLib.NumericalAnalysis.RealInterval.mem_leftHalf_or_rightHalf`.
- `PaperLib.NumericalAnalysis.RealBox.splitAt`,
  `PaperLib.NumericalAnalysis.RealBox.mem_splitAt_iff`,
  `PaperLib.NumericalAnalysis.RealBox.splitAt_fst_le`,
  `PaperLib.NumericalAnalysis.RealBox.splitAt_snd_le`,
  `PaperLib.NumericalAnalysis.RealBox.volume_splitAt_fst`,
  `PaperLib.NumericalAnalysis.RealBox.volume_splitAt_snd`,
  `PaperLib.NumericalAnalysis.RealBox.bisectStep`,
  `PaperLib.NumericalAnalysis.RealBox.mem_bisectStep_iff`,
  `PaperLib.NumericalAnalysis.RealBox.bisectStep_fst_le`,
  `PaperLib.NumericalAnalysis.RealBox.bisectStep_snd_le`,
  `PaperLib.NumericalAnalysis.RealBox.bisectChild`,
  `PaperLib.NumericalAnalysis.RealBox.iterBisectStep`,
  `PaperLib.NumericalAnalysis.RealBox.iterBisectStep_le`,
  `PaperLib.NumericalAnalysis.RealBox.maxWidth_iter_bisectStep_add_le`,
  `PaperLib.NumericalAnalysis.RealBox.maxWidth_iter_bisectStep_le`,
  `PaperLib.NumericalAnalysis.RealBox.verifyGt`,
  `PaperLib.NumericalAnalysis.RealBox.forall_lt_of_verifyGt`,
  `PaperLib.NumericalAnalysis.RealBox.exists_verifyGt_eq_true`.
- `PaperLib.NumericalAnalysis.AffineBound`, `PaperLib.NumericalAnalysis.AffineBound.eval`,
  `PaperLib.NumericalAnalysis.AffineBound.eval_def`,
  `PaperLib.NumericalAnalysis.AffineBound.eval_apply`,
  `PaperLib.NumericalAnalysis.AffineBound.boxIntegralFormula`,
  `PaperLib.NumericalAnalysis.AffineBound.boxIntegralSimplified`,
  `PaperLib.NumericalAnalysis.AffineBound.boxIntegralFormula_eq_simplified`,
  `PaperLib.NumericalAnalysis.AffineBound.integral_eval_set_eq_boxIntegralFormula`,
  `PaperLib.NumericalAnalysis.AffineBound.integral_eval_set_eq_simplified`.

## References

- R. E. Moore, R. B. Kearfott, and M. J. Cloud, *Introduction to Interval Analysis*,
  SIAM, 2009, `doi:10.1137/1.9780898717716`.
-/

public section

open _root_.NumericalAnalysis

namespace PaperLib.NumericalAnalysis

noncomputable section

/-! ### Private fold-maximum helpers -/

private lemma fold_max_le_iff {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ) (w : ℝ) :
    s.fold max b f ≤ w ↔ b ≤ w ∧ ∀ x ∈ s, f x ≤ w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha, max_le_iff, ih, Finset.forall_mem_insert]; tauto

private lemma exists_eq_fold_max {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (b : ℝ) (f : ι → ℝ) (hb : ∀ x ∈ s, b ≤ f x) : ∃ x ∈ s, f x = s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hs; simp at hx
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · exact ⟨a, Finset.mem_insert_self a ∅, by
        simp [max_eq_left (hb a (Finset.mem_insert_self a ∅))]⟩
    · obtain ⟨y, hy, hy_eq⟩ := ih hs' fun x hx ↦ hb x (Finset.mem_insert_of_mem hx)
      rcases le_total (f a) (s.fold max b f) with hle | hle
      · exact ⟨y, Finset.mem_insert_of_mem hy, by rw [hy_eq, max_eq_right hle]⟩
      · exact ⟨a, Finset.mem_insert_self a s, (max_eq_left hle).symm⟩

/-! ### Multi-dimensional closed hyper-rectangles (`RealBox`) -/

/-- A nonempty closed coordinate hyper-rectangle in `Fin d → ℝ`, represented by its coordinate
intervals `coord : Fin d → RealInterval`. -/
@[ext]
structure RealBox (d : ℕ) where
  /-- Coordinate interval along each axis `i : Fin d`. -/
  coord : Fin d → RealInterval

namespace RealBox

variable {d : ℕ}

/-- Membership predicate: `x : Fin d → ℝ` belongs to `B` when `x i ∈ B.coord i` for every
coordinate `i : Fin d`. -/
@[expose]
def mem (B : RealBox d) (x : Fin d → ℝ) : Prop := ∀ i, (B.coord i).mem (x i)

/-- Definitional characterization of box membership. -/
theorem mem_def (B : RealBox d) (x : Fin d → ℝ) : B.mem x ↔ ∀ i, (B.coord i).mem (x i) := Iff.rfl

/-- Simplification of membership for `RealBox.mk`. -/
@[simp, grind =]
lemma mem_mk (coord : Fin d → RealInterval) (x : Fin d → ℝ) :
    (RealBox.mk coord).mem x ↔ ∀ i, (coord i).mem (x i) := Iff.rfl

/-- Characterization of `B.mem x` as membership in the Cartesian product `Set.pi Set.univ`. -/
theorem mem_iff_pi_Icc (B : RealBox d) (x : Fin d → ℝ) : B.mem x ↔
    x ∈ Set.pi Set.univ fun i ↦ Set.Icc (B.coord i).lo (B.coord i).hi := by
  simp only [mem_def, RealInterval.mem_Icc_iff, Set.mem_pi, Set.mem_univ, true_implies]

/-- The underlying subset of `Fin d → ℝ` enclosed by `B`. -/
@[expose]
def set (B : RealBox d) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (B.coord i).lo (B.coord i).hi

/-- Equivalence between `x ∈ B.set` and `B.mem x`. -/
@[simp]
theorem mem_set_iff (B : RealBox d) (x : Fin d → ℝ) : x ∈ B.set ↔ B.mem x :=
  (B.mem_iff_pi_Icc x).symm

/-- Every closed hyper-rectangle `B.set` is compact in `Fin d → ℝ`. -/
theorem isCompact_set (B : RealBox d) : IsCompact B.set := isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every closed hyper-rectangle `B.set` is nonempty. -/
theorem nonempty_set (B : RealBox d) : B.set.Nonempty :=
  ⟨fun i ↦ (B.coord i).lo, fun i _ ↦ Set.left_mem_Icc.mpr (B.coord i).le⟩

/-- Coordinatewise midpoint of `B`. -/
@[expose]
def mid (B : RealBox d) : Fin d → ℝ := fun i ↦ (B.coord i).mid

/-- Coordinate evaluation of `B.mid`. -/
@[simp, grind =]
lemma mid_apply (B : RealBox d) (i : Fin d) : B.mid i = (B.coord i).mid := rfl

/-- Every closed hyper-rectangle encloses its midpoint `B.mid`. -/
theorem mem_mid (B : RealBox d) : B.mem B.mid := fun i ↦ by
  rw [mid_apply, RealInterval.mem_iff_abs_sub_mid_le_rad, sub_self, abs_zero]
  exact (B.coord i).rad_nonneg

/-- Non-vacuity: every closed hyper-rectangle encloses at least one point. -/
theorem nonempty (B : RealBox d) : ∃ x, B.mem x := ⟨B.mid, B.mem_mid⟩

/-- One-dimensional box `[I]` built from a single real interval `I`. -/
@[expose]
def singleton (I : RealInterval) : RealBox 1 := ⟨fun _ ↦ I⟩

/-- Characterization of membership in a one-dimensional box `RealBox.singleton I`. -/
@[simp, grind =]
theorem mem_singleton_iff (I : RealInterval) (x : Fin 1 → ℝ) : (singleton I).mem x ↔ I.mem (x 0) :=
  (mem_mk _ x).trans Fin.forall_fin_one

/-- Closed hypercube `[c - r, c + r]^d` with center `c` and nonnegative radius `r`. -/
@[expose]
def ofCenterRadius (c : Fin d → ℝ) (r : ℝ) (hr : 0 ≤ r) : RealBox d :=
  ⟨fun i ↦ RealInterval.ofMidRad (c i) r hr⟩

/-- Characterization of membership in `ofCenterRadius c r hr` via `ℓ^∞` distance
`|x i - c i| ≤ r`. -/
theorem mem_ofCenterRadius_iff (c : Fin d → ℝ) (r : ℝ) (hr : 0 ≤ r) (x : Fin d → ℝ) :
    (ofCenterRadius c r hr).mem x ↔ ∀ i, |x i - c i| ≤ r := by
  simp only [ofCenterRadius, mem_mk, RealInterval.mem_ofMidRad_iff]

/-- Subbox inclusion partial order: `B₁ ≤ B₂` when `B₁` is coordinatewise contained in `B₂`. -/
instance instPartialOrder : PartialOrder (RealBox d) where
  le B₁ B₂ := ∀ i, (B₂.coord i).lo ≤ (B₁.coord i).lo ∧ (B₁.coord i).hi ≤ (B₂.coord i).hi
  le_refl B i := ⟨_root_.le_rfl, _root_.le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ i :=
    ⟨_root_.le_trans (h₂₃ i).1 (h₁₂ i).1, _root_.le_trans (h₁₂ i).2 (h₂₃ i).2⟩
  le_antisymm _ _ h₁₂ h₂₁ := RealBox.ext (funext fun i ↦ RealInterval.ext
    (_root_.le_antisymm (h₂₁ i).1 (h₁₂ i).1) (_root_.le_antisymm (h₁₂ i).2 (h₂₁ i).2))

/-- Definitional characterization of the subbox partial order `B₁ ≤ B₂`. -/
theorem le_def (B₁ B₂ : RealBox d) : B₁ ≤ B₂ ↔
    ∀ i, (B₂.coord i).lo ≤ (B₁.coord i).lo ∧ (B₁.coord i).hi ≤ (B₂.coord i).hi := Iff.rfl

/-- Reflexivity of the subbox partial order. -/
theorem le_refl (B : RealBox d) : B ≤ B := _root_.le_refl B

/-- Transitivity of the subbox partial order. -/
theorem le_trans {B₁ B₂ B₃ : RealBox d} (h₁₂ : B₁ ≤ B₂) (h₂₃ : B₂ ≤ B₃) : B₁ ≤ B₃ :=
  _root_.le_trans h₁₂ h₂₃

/-- Monotonicity of box membership under subbox inclusion `B₁ ≤ B₂`. -/
theorem mem_of_le {B₁ B₂ : RealBox d} {x : Fin d → ℝ} (h : B₁ ≤ B₂) (hx : B₁.mem x) : B₂.mem x :=
  fun i ↦ RealInterval.mem_of_le ((B₁.le_def B₂).mp h i).1 ((B₁.le_def B₂).mp h i).2 (hx i)

/-- Monotonicity of the underlying set `B.set` under subbox inclusion `B₁ ≤ B₂`. -/
theorem set_subset_of_le {B₁ B₂ : RealBox d} (h : B₁ ≤ B₂) : B₁.set ⊆ B₂.set :=
  fun x hx ↦ (B₂.mem_set_iff x).mpr (mem_of_le h ((B₁.mem_set_iff x).mp hx))

/-- Equivalence between the subbox partial order `B₁ ≤ B₂` and set inclusion `B₁.set ⊆ B₂.set`. -/
theorem le_iff_set_subset {B₁ B₂ : RealBox d} : B₁ ≤ B₂ ↔ B₁.set ⊆ B₂.set := by
  refine ⟨set_subset_of_le, fun h ↦ (B₁.le_def B₂).mpr fun i ↦ ?_⟩
  have hlo : B₂.mem fun j ↦ (B₁.coord j).lo :=
    (B₂.mem_set_iff _).mp (h ((B₁.mem_set_iff _).mpr fun j ↦ (B₁.coord j).mem_lo))
  have hhi : B₂.mem fun j ↦ (B₁.coord j).hi :=
    (B₂.mem_set_iff _).mp (h ((B₁.mem_set_iff _).mpr fun j ↦ (B₁.coord j).mem_hi))
  exact ⟨(((B₂.coord i).mem_def _).mp (hlo i)).1, (((B₂.coord i).mem_def _).mp (hhi i)).2⟩

/-- Lebesgue volume `∏ i, (B.coord i).wid` of a closed hyper-rectangle `B`. -/
@[expose]
def volume (B : RealBox d) : ℝ := ∏ i : Fin d, (B.coord i).wid

/-- Definitional formula for box volume. -/
theorem volume_def (B : RealBox d) : B.volume = ∏ i : Fin d, (B.coord i).wid := rfl

/-- Box volume is always nonnegative. -/
theorem volume_nonneg (B : RealBox d) : 0 ≤ B.volume :=
  Finset.prod_nonneg fun i _ ↦ (B.coord i).wid_nonneg

/-- Box volume is strictly positive if and only if every coordinate interval has `lo < hi`. -/
theorem volume_pos_iff (B : RealBox d) : 0 < B.volume ↔ ∀ i, (B.coord i).lo < (B.coord i).hi := by
  rw [volume_def]; constructor
  · intro hpos i; rw [← sub_pos, ← RealInterval.wid_def]; by_contra hle; push Not at hle
    have hprod : (∏ j : Fin d, (B.coord j).wid) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (_root_.le_antisymm hle (B.coord i).wid_nonneg)
    linarith
  · intro hlt; exact Finset.prod_pos fun i _ ↦ by rw [RealInterval.wid_def, sub_pos]; exact hlt i

/-- Maximum coordinate width `max_{i} (B.coord i).wid` (equal to `0` when `d = 0`). -/
@[expose]
def maxWidth (B : RealBox d) : ℝ := Finset.univ.fold max 0 fun i ↦ (B.coord i).wid

/-- Definitional formula for `B.maxWidth`. -/
theorem maxWidth_def (B : RealBox d) :
    B.maxWidth = Finset.univ.fold max 0 fun i ↦ (B.coord i).wid := rfl

/-- Maximum coordinate width is always nonnegative. -/
theorem maxWidth_nonneg (B : RealBox d) : 0 ≤ B.maxWidth :=
  ((fold_max_le_iff Finset.univ 0 (fun j ↦ (B.coord j).wid) B.maxWidth).mp _root_.le_rfl).1

/-- Every coordinate width is bounded above by `B.maxWidth`. -/
theorem wid_le_maxWidth (B : RealBox d) (i : Fin d) : (B.coord i).wid ≤ B.maxWidth :=
  ((fold_max_le_iff Finset.univ 0 (fun j ↦ (B.coord j).wid) B.maxWidth).mp _root_.le_rfl).2
    i (Finset.mem_univ i)

/-- Characterization of `B.maxWidth ≤ w` for nonnegative `w : ℝ`. -/
theorem maxWidth_le_iff {B : RealBox d} {w : ℝ} (hw : 0 ≤ w) :
    B.maxWidth ≤ w ↔ ∀ i, (B.coord i).wid ≤ w := by
  rw [maxWidth_def, fold_max_le_iff]
  exact ⟨fun h i ↦ h.2 i (Finset.mem_univ i), fun h ↦ ⟨hw, fun i _ ↦ h i⟩⟩

/-- When `0 < d`, some coordinate `i : Fin d` attains the maximum width `B.maxWidth`. -/
theorem exists_wid_eq_maxWidth {d : ℕ} (hd : 0 < d) (B : RealBox d) :
    ∃ i : Fin d, (B.coord i).wid = B.maxWidth := by
  rw [maxWidth_def]
  obtain ⟨i, _, hi⟩ := exists_eq_fold_max Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩ 0 _
    fun i _ ↦ (B.coord i).wid_nonneg
  exact ⟨i, hi⟩

/-- For any two points `x, y ∈ B`, every coordinate difference `|x i - y i|` is bounded by
`B.maxWidth`. -/
theorem abs_sub_le_maxWidth {d : ℕ} {B : RealBox d} {x y : Fin d → ℝ}
    (hx : B.mem x) (hy : B.mem y) (i : Fin d) : |x i - y i| ≤ B.maxWidth := by
  have h1 : |x i - y i| ≤ (B.coord i).wid := by
    rw [RealInterval.wid_def, abs_le]
    constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
  exact _root_.le_trans h1 (B.wid_le_maxWidth i)

end RealBox

/-! ### Interval bisection halves -/

namespace RealInterval

/-- Lower half `[I.lo, I.mid]` of a closed real interval `I`. -/
@[expose]
def leftHalf (I : RealInterval) : RealInterval :=
  ⟨I.lo, I.mid, by rw [RealInterval.mid_def]; linarith [I.le]⟩

/-- Upper half `[I.mid, I.hi]` of a closed real interval `I`. -/
@[expose]
def rightHalf (I : RealInterval) : RealInterval :=
  ⟨I.mid, I.hi, by rw [RealInterval.mid_def]; linarith [I.le]⟩

/-- Lower endpoint of `RealInterval.leftHalf I`. -/
@[simp]
theorem leftHalf_lo (I : RealInterval) : (leftHalf I).lo = I.lo := rfl

/-- Upper endpoint of `RealInterval.leftHalf I`. -/
@[simp]
theorem leftHalf_hi (I : RealInterval) : (leftHalf I).hi = I.mid := rfl

/-- Lower endpoint of `RealInterval.rightHalf I`. -/
@[simp]
theorem rightHalf_lo (I : RealInterval) : (rightHalf I).lo = I.mid := rfl

/-- Upper endpoint of `RealInterval.rightHalf I`. -/
@[simp]
theorem rightHalf_hi (I : RealInterval) : (rightHalf I).hi = I.hi := rfl

/-- Bisection halves interval width on the left half. -/
theorem wid_leftHalf (I : RealInterval) : (leftHalf I).wid = I.wid / 2 := by
  rw [RealInterval.wid_def, leftHalf_lo, leftHalf_hi, RealInterval.mid_def, RealInterval.wid_def]
  ring

/-- Bisection halves interval width on the right half. -/
theorem wid_rightHalf (I : RealInterval) : (rightHalf I).wid = I.wid / 2 := by
  rw [RealInterval.wid_def, rightHalf_lo, rightHalf_hi, RealInterval.mid_def, RealInterval.wid_def]
  ring

/-- Every point of `I` lies in `RealInterval.leftHalf I` or `RealInterval.rightHalf I`,
and conversely. -/
theorem mem_leftHalf_or_rightHalf (I : RealInterval) (x : ℝ) :
    I.mem x ↔ (leftHalf I).mem x ∨ (rightHalf I).mem x := by
  rw [RealInterval.mem_def, RealInterval.mem_def, RealInterval.mem_def,
    leftHalf_lo, leftHalf_hi, rightHalf_lo, rightHalf_hi]
  exact ⟨fun ⟨h1, h2⟩ ↦ (le_total x I.mid).elim (fun hm ↦ Or.inl ⟨h1, hm⟩)
      (fun hm ↦ Or.inr ⟨hm, h2⟩),
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, le_trans h2 (rightHalf I).le⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨le_trans (leftHalf I).le h1, h2⟩)⟩

end RealInterval

/-! ### Coordinate bisection and branch-and-bound verification (`RealBox`) -/

namespace RealBox

variable {d : ℕ}

/-- Splits `B` along coordinate `k : Fin d` into its left and right subboxes. -/
@[expose]
def splitAt (B : RealBox d) (k : Fin d) : RealBox d × RealBox d :=
  (⟨Function.update B.coord k (RealInterval.leftHalf (B.coord k))⟩,
   ⟨Function.update B.coord k (RealInterval.rightHalf (B.coord k))⟩)

@[simp]
private lemma splitAt_fst_coord (B : RealBox d) (k : Fin d) :
    (B.splitAt k).1.coord = Function.update B.coord k (RealInterval.leftHalf (B.coord k)) := rfl

@[simp]
private lemma splitAt_snd_coord (B : RealBox d) (k : Fin d) :
    (B.splitAt k).2.coord = Function.update B.coord k (RealInterval.rightHalf (B.coord k)) := rfl

/-- Splitting `B` along coordinate `k` covers `B` without loss of points. -/
theorem mem_splitAt_iff (B : RealBox d) (k : Fin d) (x : Fin d → ℝ) :
    B.mem x ↔ (B.splitAt k).1.mem x ∨ (B.splitAt k).2.mem x := by
  classical
  simp only [mem_def, splitAt_fst_coord, splitAt_snd_coord]
  refine ⟨fun hx ↦ (RealInterval.mem_leftHalf_or_rightHalf (B.coord k) (x k)).mp (hx k) |>.elim
      (fun hl ↦ Or.inl fun i ↦ by
        rcases eq_or_ne i k with rfl | h <;> simp [Function.update_of_ne, *])
      (fun hr ↦ Or.inr fun i ↦ by
        rcases eq_or_ne i k with rfl | h <;> simp [Function.update_of_ne, *]),
    fun h i ↦ h.elim (fun hl ↦ ?_) (fun hr ↦ ?_)⟩ <;>
    rcases eq_or_ne i k with rfl | h
  · exact (RealInterval.mem_leftHalf_or_rightHalf _ _).mpr (Or.inl (by simpa using hl i))
  · simpa [Function.update_of_ne h] using hl i
  · exact (RealInterval.mem_leftHalf_or_rightHalf _ _).mpr (Or.inr (by simpa using hr i))
  · simpa [Function.update_of_ne h] using hr i

private lemma splitAt_le_aux (B : RealBox d) (k : Fin d) (I : RealInterval)
    (hI : (B.coord k).lo ≤ I.lo ∧ I.hi ≤ (B.coord k).hi) :
    (⟨Function.update B.coord k I⟩ : RealBox d) ≤ B := by
  classical
  rw [le_def]; intro i
  rcases eq_or_ne i k with rfl | hik
  · simpa using hI
  · simp [Function.update_of_ne hik]

/-- The left subbox of `B.splitAt k` is contained in `B`. -/
theorem splitAt_fst_le (B : RealBox d) (k : Fin d) : (B.splitAt k).1 ≤ B :=
  B.splitAt_le_aux k _ ⟨_root_.le_rfl,
    by rw [RealInterval.leftHalf_hi, RealInterval.mid_def]; linarith [(B.coord k).le]⟩

/-- The right subbox of `B.splitAt k` is contained in `B`. -/
theorem splitAt_snd_le (B : RealBox d) (k : Fin d) : (B.splitAt k).2 ≤ B :=
  B.splitAt_le_aux k _
    ⟨by rw [RealInterval.rightHalf_lo, RealInterval.mid_def]; linarith [(B.coord k).le],
     _root_.le_rfl⟩

/-- Splitting `B` along coordinate `k` halves the volume on the left subbox. -/
theorem volume_splitAt_fst (B : RealBox d) (k : Fin d) :
    (B.splitAt k).1.volume = B.volume / 2 := by
  classical
  simp only [volume_def, splitAt_fst_coord]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ (B.coord j).wid) (Finset.mem_univ k),
    Function.update_self, RealInterval.wid_leftHalf]
  have herase : (∏ j ∈ Finset.univ.erase k,
      (Function.update B.coord k (RealInterval.leftHalf (B.coord k)) j).wid) =
      ∏ j ∈ Finset.univ.erase k, (B.coord j).wid :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [herase]
  ring

/-- Splitting `B` along coordinate `k` halves the volume on the right subbox. -/
theorem volume_splitAt_snd (B : RealBox d) (k : Fin d) :
    (B.splitAt k).2.volume = B.volume / 2 := by
  classical
  simp only [volume_def, splitAt_snd_coord]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ (B.coord j).wid) (Finset.mem_univ k),
    Function.update_self, RealInterval.wid_rightHalf]
  have herase : (∏ j ∈ Finset.univ.erase k,
      (Function.update B.coord k (RealInterval.rightHalf (B.coord k)) j).wid) =
      ∏ j ∈ Finset.univ.erase k, (B.coord j).wid :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [herase]
  ring

/-- Single longest-edge bisection step: returns `(B, B)` when `d = 0`, and splits at a
coordinate attaining `B.maxWidth` when `d = n + 1`. -/
@[expose]
def bisectStep : {d : ℕ} → RealBox d → RealBox d × RealBox d
  | 0, B => (B, B)
  | n + 1, B => B.splitAt (Classical.choose (B.exists_wid_eq_maxWidth (Nat.succ_pos n)))

/-- Longest-edge bisection covers `B` without loss of points. -/
theorem mem_bisectStep_iff {d : ℕ} (B : RealBox d) (x : Fin d → ℝ) :
    B.mem x ↔ B.bisectStep.1.mem x ∨ B.bisectStep.2.mem x := by
  cases d with
  | zero => simp [bisectStep]
  | succ n => exact B.mem_splitAt_iff _ x

/-- The left child of `B.bisectStep` is a subbox of `B`. -/
theorem bisectStep_fst_le {d : ℕ} (B : RealBox d) : B.bisectStep.1 ≤ B := by
  cases d with
  | zero => exact B.le_refl
  | succ n => exact B.splitAt_fst_le _

/-- The right child of `B.bisectStep` is a subbox of `B`. -/
theorem bisectStep_snd_le {d : ℕ} (B : RealBox d) : B.bisectStep.2 ≤ B := by
  cases d with
  | zero => exact B.le_refl
  | succ n => exact B.splitAt_snd_le _

/-- Selects the left (`false`) or right (`true`) child box produced by `B.bisectStep`. -/
@[expose]
def bisectChild (B : RealBox d) (right : Bool) : RealBox d :=
  if right then B.bisectStep.2 else B.bisectStep.1

private lemma bisectChild_le (B : RealBox d) (right : Bool) : B.bisectChild right ≤ B := by
  cases right <;> [exact B.bisectStep_fst_le; exact B.bisectStep_snd_le]

private lemma coord_wid_bisectChild_le (B : RealBox d) (right : Bool) (i : Fin d) :
    ((B.bisectChild right).coord i).wid ≤ (B.coord i).wid := by
  have hle := ((B.bisectChild right).le_def B).mp (B.bisectChild_le right) i
  rw [RealInterval.wid_def, RealInterval.wid_def]; linarith [hle.1, hle.2]

/-- Iterates `bisectStep` for `k` steps along a Boolean branch selector `dir : ℕ → Bool`. -/
@[expose]
def iterBisectStep (B : RealBox d) (dir : ℕ → Bool) : ℕ → RealBox d
  | 0 => B
  | k + 1 => (B.bisectChild (dir 0)).iterBisectStep (fun i ↦ dir (i + 1)) k

/-- Every box produced along a bisection branch is a subbox of the initial box `B`. -/
theorem iterBisectStep_le (B : RealBox d) (dir : ℕ → Bool) :
    ∀ k : ℕ, B.iterBisectStep dir k ≤ B
  | 0 => B.le_refl
  | k + 1 => RealBox.le_trans
      ((B.bisectChild (dir 0)).iterBisectStep_le (fun i ↦ dir (i + 1)) k)
      (B.bisectChild_le (dir 0))

private lemma coord_wid_iterBisectStep_le (B : RealBox d) (dir : ℕ → Bool) :
    ∀ (k : ℕ) (i : Fin d), ((B.iterBisectStep dir k).coord i).wid ≤ (B.coord i).wid
  | 0, _ => _root_.le_rfl
  | k + 1, i => _root_.le_trans
      ((B.bisectChild (dir 0)).coord_wid_iterBisectStep_le (fun j ↦ dir (j + 1)) k i)
      (B.coord_wid_bisectChild_le (dir 0) i)

private lemma maxWidth_iterBisectStep_mono (B : RealBox d) (dir : ℕ → Bool) (k : ℕ) :
    (B.iterBisectStep dir k).maxWidth ≤ B.maxWidth :=
  (maxWidth_le_iff B.maxWidth_nonneg).mpr fun i ↦
    _root_.le_trans (B.coord_wid_iterBisectStep_le dir k i) (B.wid_le_maxWidth i)

private lemma iterBisectStep_add (B : RealBox d) (dir : ℕ → Bool) :
    ∀ a b : ℕ, B.iterBisectStep dir (a + b) =
      (B.iterBisectStep dir a).iterBisectStep (fun i ↦ dir (a + i)) b
  | 0, b => by simp [iterBisectStep]
  | a + 1, b => by
    rw [Nat.add_right_comm, iterBisectStep, iterBisectStep]
    have hfun : (fun i ↦ dir (a + i + 1)) = (fun i ↦ dir (a + 1 + i)) :=
      funext fun i ↦ by rw [Nat.add_right_comm]
    simpa [hfun] using (B.bisectChild (dir 0)).iterBisectStep_add (fun i ↦ dir (i + 1)) a b

private lemma coord_wid_iterBisectStep_le_of_le (B : RealBox d) (dir : ℕ → Bool)
    {a b : ℕ} (hab : a ≤ b) (i : Fin d) :
    ((B.iterBisectStep dir b).coord i).wid ≤ ((B.iterBisectStep dir a).coord i).wid := by
  have h1 : B.iterBisectStep dir b = B.iterBisectStep dir (a + (b - a)) := by
    congr 1; exact (Nat.add_sub_of_le hab).symm
  rw [h1.trans (B.iterBisectStep_add dir a (b - a))]
  exact (B.iterBisectStep dir a).coord_wid_iterBisectStep_le _ _ _

private lemma maxWidth_iterBisectStep_le_of_le (B : RealBox d) (dir : ℕ → Bool)
    {a b : ℕ} (hab : a ≤ b) :
    (B.iterBisectStep dir b).maxWidth ≤ (B.iterBisectStep dir a).maxWidth :=
  (maxWidth_le_iff (B.iterBisectStep dir a).maxWidth_nonneg).mpr fun i ↦
    _root_.le_trans (B.coord_wid_iterBisectStep_le_of_le dir hab i)
      ((B.iterBisectStep dir a).wid_le_maxWidth i)

private lemma maxWidth_iterBisectStep_succ_le_half (n : ℕ) (B : RealBox (n + 1))
    (dir : ℕ → Bool) :
    (B.iterBisectStep dir (n + 1)).maxWidth ≤ B.maxWidth / 2 := by
  let X : ℕ → RealBox (n + 1) := B.iterBisectStep dir
  by_contra hlt; push Not at hlt
  obtain ⟨i₀, hi₀⟩ := (X (n + 1)).exists_wid_eq_maxWidth (Nat.succ_pos n)
  let k : Fin (n + 1) → Fin (n + 1) :=
    fun t ↦ Classical.choose ((X t).exists_wid_eq_maxWidth (Nat.succ_pos n))
  have hk_spec : ∀ t : Fin (n + 1), ((X t).coord (k t)).wid = (X t).maxWidth :=
    fun t ↦ Classical.choose_spec ((X t).exists_wid_eq_maxWidth (Nat.succ_pos n))
  have hk_gt : ∀ t : Fin (n + 1), B.maxWidth / 2 < ((X t).coord (k t)).wid := fun t ↦ by
    rw [hk_spec t]
    exact lt_of_lt_of_le hlt (B.maxWidth_iterBisectStep_le_of_le dir (Nat.le_of_lt t.isLt))
  have hk_next_le : ∀ t : Fin (n + 1), ((X (t + 1)).coord (k t)).wid ≤ B.maxWidth / 2 := fun t ↦ by
    have hstep : X (t + 1) = (X t).bisectChild (dir t) := by
      dsimp [X]; rw [B.iterBisectStep_add dir t 1]; rfl
    have hwid_half : ((X (t + 1)).coord (k t)).wid = ((X t).coord (k t)).wid / 2 := by
      rw [hstep]; cases dir t <;> simp [bisectChild, bisectStep, k, RealInterval.wid_leftHalf,
        RealInterval.wid_rightHalf]
    rw [hwid_half, hk_spec t]
    exact div_le_div_of_nonneg_right (B.maxWidth_iterBisectStep_mono dir t) (by norm_num)
  have hk_inj : Function.Injective k := fun t₁ t₂ heq ↦ by
    rcases lt_trichotomy (t₁ : ℕ) (t₂ : ℕ) with h12 | h12 | h21
    · exact absurd (lt_of_lt_of_le (heq ▸ hk_gt t₂) (_root_.le_trans
        (B.coord_wid_iterBisectStep_le_of_le dir h12 (k t₁)) (hk_next_le t₁))) (lt_irrefl _)
    · exact Fin.ext h12
    · exact absurd (lt_of_lt_of_le (heq.symm ▸ hk_gt t₁) (_root_.le_trans
        (B.coord_wid_iterBisectStep_le_of_le dir h21 (k t₂)) (hk_next_le t₂))) (lt_irrefl _)
  obtain ⟨t, ht⟩ := Finite.injective_iff_surjective.mp hk_inj i₀
  exact absurd (lt_of_lt_of_le (hi₀ ▸ hlt) (_root_.le_trans
    (ht ▸ B.coord_wid_iterBisectStep_le_of_le dir t.isLt (k t)) (hk_next_le t))) (lt_irrefl _)

/-- Block halving: every `d` consecutive longest-edge bisection steps from step `t` at least
halve `maxWidth`. -/
theorem maxWidth_iter_bisectStep_add_le {d : ℕ} (B : RealBox d) (dir : ℕ → Bool) (t : ℕ) :
    (B.iterBisectStep dir (t + d)).maxWidth ≤ (B.iterBisectStep dir t).maxWidth / 2 := by
  cases d with
  | zero =>
    rw [add_zero]
    have h0 : (B.iterBisectStep dir t).maxWidth = 0 := by
      simp [maxWidth_def, Finset.univ_eq_empty]
    rw [h0]
    norm_num
  | succ n =>
    rw [B.iterBisectStep_add dir t (n + 1)]
    exact maxWidth_iterBisectStep_succ_le_half n
      (B.iterBisectStep dir t) (fun i ↦ dir (t + i))

/-- Dyadic width decay: `m * d` longest-edge bisection steps reduce `maxWidth` by at least
`2 ^ m`. -/
theorem maxWidth_iter_bisectStep_le {d : ℕ} (B : RealBox d) (dir : ℕ → Bool) (m : ℕ) :
    (B.iterBisectStep dir (m * d)).maxWidth ≤ B.maxWidth / 2 ^ m := by
  induction m generalizing B dir with
  | zero => simp [iterBisectStep]
  | succ m ih =>
    cases d with
    | zero => simp [iterBisectStep, maxWidth_def]
    | succ n =>
      rw [Nat.succ_mul]
      have h1 := maxWidth_iter_bisectStep_add_le B dir (m * (n + 1))
      have h2 := div_le_div_of_nonneg_right (ih B dir) (by norm_num : (0 : ℝ) ≤ 2)
      rw [div_div, ← pow_succ] at h2
      exact _root_.le_trans h1 h2

/-- Depth-bounded branch-and-bound verifier checking whether `δ < (F B').lo` across a
recursive bisection cover of `B` of depth at most `depth`. -/
@[expose]
def verifyGt {d : ℕ} (F : RealBox d → RealInterval) (δ : ℝ) : ℕ → RealBox d → Bool
  | 0, B => decide (δ < (F B).lo)
  | depth + 1, B =>
    if δ < (F B).lo then true
    else
      let (B₁, B₂) := B.bisectStep
      B₁.verifyGt F δ depth && B₂.verifyGt F δ depth

/-- Soundness of `RealBox.verifyGt`: if `F` is a sound interval enclosure of `f` on subboxes
`B' ≤ B` and `B.verifyGt F δ depth = true`, then `δ < f x` for all `x ∈ B`. -/
theorem forall_lt_of_verifyGt {d : ℕ} {F : RealBox d → RealInterval} {f : (Fin d → ℝ) → ℝ}
    {δ : ℝ} {depth : ℕ} {B : RealBox d}
    (hF : ∀ B' ≤ B, ∀ x, B'.mem x → (F B').mem (f x))
    (hver : B.verifyGt F δ depth = true) :
    ∀ x, B.mem x → δ < f x := by
  induction depth generalizing B with
  | zero =>
    intro x hx; rw [verifyGt, decide_eq_true_eq] at hver
    exact lt_of_lt_of_le hver (hF B B.le_refl x hx).1
  | succ depth ih =>
    intro x hx; rw [verifyGt] at hver
    split_ifs at hver with hlt
    · exact lt_of_lt_of_le hlt (hF B B.le_refl x hx).1
    · simp only [Bool.and_eq_true] at hver
      rcases (B.mem_bisectStep_iff x).mp hx with hx₁ | hx₂
      · exact ih (fun B' hB' ↦ hF B' (RealBox.le_trans hB' B.bisectStep_fst_le)) hver.1 x hx₁
      · exact ih (fun B' hB' ↦ hF B' (RealBox.le_trans hB' B.bisectStep_snd_le)) hver.2 x hx₂

private lemma exists_branch_of_verifyGt_eq_false {d : ℕ} (F : RealBox d → RealInterval) (δ : ℝ) :
    ∀ (depth : ℕ) (B : RealBox d), B.verifyGt F δ depth = false →
      ∃ dir : ℕ → Bool, (F (B.iterBisectStep dir depth)).lo ≤ δ
  | 0, B, hver => by
    rw [verifyGt, decide_eq_false_iff_not, not_lt] at hver; exact ⟨fun _ ↦ false, hver⟩
  | depth + 1, B, hver => by
    rw [verifyGt] at hver; split_ifs at hver with hlt; dsimp only at hver
    rw [Bool.and_eq_false_iff] at hver
    rcases hver with h1 | h2
    · obtain ⟨dir', hdir'⟩ := exists_branch_of_verifyGt_eq_false F δ depth B.bisectStep.1 h1
      exact ⟨fun n ↦ match n with | 0 => false | k + 1 => dir' k,
        by simpa [iterBisectStep, bisectChild] using hdir'⟩
    · obtain ⟨dir', hdir'⟩ := exists_branch_of_verifyGt_eq_false F δ depth B.bisectStep.2 h2
      exact ⟨fun n ↦ match n with | 0 => true | k + 1 => dir' k,
        by simpa [iterBisectStep, bisectChild] using hdir'⟩

/-- Completeness (termination) of `RealBox.verifyGt`: for any continuous function `f` strictly
exceeding `δ` on `B.set` and any interval extension `F` that is sound on subboxes `B' ≤ B` and
whose width vanishes uniformly with `maxWidth` on subboxes of `B`, there exists `depth : ℕ` with
`B.verifyGt F δ depth = true`. -/
theorem exists_verifyGt_eq_true {d : ℕ} {F : RealBox d → RealInterval} {f : (Fin d → ℝ) → ℝ}
    {δ : ℝ} {B : RealBox d}
    (hF : ∀ B' ≤ B, ∀ x, B'.mem x → (F B').mem (f x))
    (hcont : ContinuousOn f B.set)
    (hlt : ∀ x, B.mem x → δ < f x)
    (hwid : ∀ ε > 0, ∃ η > 0, ∀ B' ≤ B, B'.maxWidth < η → (F B').wid < ε) :
    ∃ depth : ℕ, B.verifyGt F δ depth = true := by
  obtain ⟨x₀, hx₀_set, hx₀_min⟩ := B.isCompact_set.exists_isMinOn B.nonempty_set hcont
  obtain ⟨η, hη_pos, hη_spec⟩ :=
    hwid (f x₀ - δ) (sub_pos.mpr (hlt x₀ ((B.mem_set_iff x₀).mp hx₀_set)))
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (B.maxWidth / η) (by norm_num : (1 : ℝ) < 2)
  have hm_div : B.maxWidth / 2 ^ m < η := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)]
    linarith [(div_lt_iff₀ hη_pos).mp hm]
  refine ⟨m * d, ?_⟩
  by_contra hver_ne
  obtain ⟨dir, hlo⟩ :=
    exists_branch_of_verifyGt_eq_false F δ (m * d) B (Bool.eq_false_iff.mpr hver_ne)
  set B' : RealBox d := B.iterBisectStep dir (m * d)
  have hB'_le : B' ≤ B := B.iterBisectStep_le dir (m * d)
  have hB'_wid : (F B').wid < f x₀ - δ :=
    hη_spec B' hB'_le (lt_of_le_of_lt (B.maxWidth_iter_bisectStep_le dir m) hm_div)
  have hy_min : f x₀ ≤ f B'.mid :=
    hx₀_min ((B.mem_set_iff B'.mid).mpr (mem_of_le hB'_le B'.mem_mid))
  have hy_hi : f B'.mid ≤ (F B').hi := (hF B' hB'_le B'.mid B'.mem_mid).2
  rw [RealInterval.wid_def] at hB'_wid
  linarith

end RealBox

/-! ### Affine functions and exact multi-dimensional box volume integrals -/

/-- A real affine functional `x ↦ ∑ i, coeff i * x i + offset` on `Fin d → ℝ`. -/
@[ext]
structure AffineBound (d : ℕ) where
  /-- Linear coefficient vector. -/
  coeff : Fin d → ℝ
  /-- Constant offset term. -/
  offset : ℝ

namespace AffineBound

variable {d : ℕ}

/-- Evaluates the affine function `L` at `x : Fin d → ℝ`. -/
@[expose]
def eval (L : AffineBound d) (x : Fin d → ℝ) : ℝ := (∑ i : Fin d, L.coeff i * x i) + L.offset

/-- Definitional formula for `L.eval x`. -/
theorem eval_def (L : AffineBound d) (x : Fin d → ℝ) :
    L.eval x = (∑ i : Fin d, L.coeff i * x i) + L.offset := rfl

/-- Simplification of `L.eval x`. -/
@[simp, grind =]
lemma eval_apply (L : AffineBound d) (x : Fin d → ℝ) :
    L.eval x = (∑ i : Fin d, L.coeff i * x i) + L.offset := rfl

/-- Expanded antiderivative formula for the integral of `L` over the box `B`. -/
@[expose]
def boxIntegralFormula (L : AffineBound d) (B : RealBox d) : ℝ :=
  (∑ i : Fin d, (1 / 2 : ℝ) * L.coeff i * ∏ j : Fin d,
    ((B.coord j).hi ^ (if i = j then 2 else 1) -
      (B.coord j).lo ^ (if i = j then 2 else 1))) + L.offset * B.volume

/-- Midpoint-rule formula `B.volume * L.eval B.mid` for the integral of `L` over `B`. -/
@[expose]
def boxIntegralSimplified (L : AffineBound d) (B : RealBox d) : ℝ := B.volume * L.eval B.mid

private lemma prod_pow_ite_eq (B : RealBox d) (i : Fin d) :
    (∏ j : Fin d, ((B.coord j).hi ^ (if i = j then 2 else 1) -
        (B.coord j).lo ^ (if i = j then 2 else 1))) = 2 * (B.coord i).mid * B.volume := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : (B.coord i).hi ^ (if i = i then 2 else 1) -
      (B.coord i).lo ^ (if i = i then 2 else 1) = 2 * (B.coord i).mid * (B.coord i).wid := by
    simp only [↓reduceIte]; rw [RealInterval.mid_def, RealInterval.wid_def]; ring
  have herase : (∏ j ∈ Finset.univ.erase i, ((B.coord j).hi ^ (if i = j then 2 else 1) -
      (B.coord j).lo ^ (if i = j then 2 else 1))) =
      ∏ j ∈ Finset.univ.erase i, (B.coord j).wid :=
    Finset.prod_congr rfl fun j hj ↦ by
      simp only [(Finset.mem_erase.mp hj).1.symm, ↓reduceIte, pow_one, RealInterval.wid_def]
  rw [hi, herase, mul_assoc, RealBox.volume_def,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ (B.coord j).wid) (Finset.mem_univ i)]

/-- Algebraic equivalence between the expanded box integral formula and
`B.volume * L.eval B.mid`. -/
theorem boxIntegralFormula_eq_simplified (L : AffineBound d) (B : RealBox d) :
    L.boxIntegralFormula B = L.boxIntegralSimplified B := by
  rw [boxIntegralFormula, boxIntegralSimplified, eval_apply]
  have hsum : (∑ i : Fin d, (1 / 2 : ℝ) * L.coeff i * ∏ j : Fin d,
      ((B.coord j).hi ^ (if i = j then 2 else 1) -
        (B.coord j).lo ^ (if i = j then 2 else 1))) =
      B.volume * ∑ i : Fin d, L.coeff i * B.mid i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [prod_pow_ite_eq B i, RealBox.mid_apply]; ring
  rw [hsum]; ring

private lemma integral_indicator_Icc_const_mul (a b c : ℝ) (hab : a ≤ b) :
    ∫ t : ℝ, (Set.Icc a b).indicator (fun s ↦ c * s) t ∂MeasureTheory.volume =
      (1 / 2 : ℝ) * c * (b ^ 2 - a ^ 2) := by
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_id]
  ring

private lemma integral_indicator_Icc_one (a b : ℝ) (hab : a ≤ b) :
    ∫ t : ℝ, (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) t ∂MeasureTheory.volume = b - a := by
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
    MeasureTheory.measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    smul_eq_mul, mul_one]

private lemma integrable_indicator_Icc_const_mul (a b c : ℝ) :
    MeasureTheory.Integrable ((Set.Icc a b).indicator fun s ↦ c * s) MeasureTheory.volume :=
  (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.integrable_indicator
    measurableSet_Icc

private lemma integrable_indicator_Icc_one (a b : ℝ) :
    MeasureTheory.Integrable ((Set.Icc a b).indicator fun _ ↦ (1 : ℝ)) MeasureTheory.volume :=
  continuousOn_const.integrableOn_Icc.integrable_indicator measurableSet_Icc

private lemma indicator_box_eq_prod {d : ℕ} (B : RealBox d) (g : Fin d → ℝ → ℝ) (x : Fin d → ℝ) :
    B.set.indicator (fun y ↦ ∏ j : Fin d, g j (y j)) x =
      ∏ j : Fin d, (Set.Icc (B.coord j).lo (B.coord j).hi).indicator (g j) (x j) := by
  by_cases hx : x ∈ B.set
  · rw [Set.indicator_of_mem hx]
    exact Finset.prod_congr rfl fun j _ ↦
      (Set.indicator_of_mem ((Set.mem_pi.mp hx) j (Set.mem_univ j)) (g j)).symm
  · rw [Set.indicator_of_notMem hx]
    have hex : ∃ j : Fin d, x j ∉ Set.Icc (B.coord j).lo (B.coord j).hi := by
      by_contra hall; push Not at hall; exact hx fun j _ ↦ hall j
    obtain ⟨j₀, hj₀⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)).symm

private lemma indicator_box_const {d : ℕ} (B : RealBox d) (c : ℝ) :
    B.set.indicator (fun _ : Fin d → ℝ ↦ c) = fun x ↦ c * ∏ j : Fin d,
      (Set.Icc (B.coord j).lo (B.coord j).hi).indicator (fun _ ↦ (1 : ℝ)) (x j) := by
  ext x; have h1 := indicator_box_eq_prod B (fun _ _ ↦ (1 : ℝ)) x
  by_cases hx : x ∈ B.set
  · simp only [Set.indicator_of_mem hx, Finset.prod_const_one] at h1 ⊢; rw [← h1, mul_one]
  · simp only [Set.indicator_of_notMem hx] at h1 ⊢; rw [← h1, mul_zero]

private lemma prod_ite_single {d : ℕ} (i : Fin d) (v : Fin d → ℝ) :
    (∏ j : Fin d, if i = j then v j else 1) = v i := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  rw [Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm], mul_one]

private lemma indicator_box_coord_mul {d : ℕ} (B : RealBox d) (c : ℝ) (i : Fin d) :
    B.set.indicator (fun x ↦ c * x i) = fun x ↦ ∏ j : Fin d,
      (Set.Icc (B.coord j).lo (B.coord j).hi).indicator
        (fun s ↦ if i = j then c * s else 1) (x j) := by
  ext x
  rw [show (fun y : Fin d → ℝ ↦ c * y i) = fun y ↦ ∏ j : Fin d, if i = j then c * y j else 1 from
    funext fun y ↦ (prod_ite_single i fun j ↦ c * y j).symm]
  exact indicator_box_eq_prod B (fun j s ↦ if i = j then c * s else 1) x

private lemma integrable_box_coord_mul {d : ℕ} (B : RealBox d) (c : ℝ) (i : Fin d) :
    MeasureTheory.Integrable (B.set.indicator fun x ↦ c * x i)
      (MeasureTheory.Measure.pi fun _ : Fin d ↦ MeasureTheory.volume) := by
  rw [indicator_box_coord_mul]
  refine MeasureTheory.Integrable.fin_nat_prod fun j ↦ ?_
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]; exact integrable_indicator_Icc_const_mul _ _ _
  · simp only [hij, ↓reduceIte]; exact integrable_indicator_Icc_one _ _

private lemma integral_box_coord_mul {d : ℕ} (B : RealBox d) (c : ℝ) (i : Fin d) :
    ∫ x in B.set, c * x i ∂(MeasureTheory.Measure.pi fun _ : Fin d ↦ MeasureTheory.volume) =
      (1 / 2 : ℝ) * c * ∏ j : Fin d,
        ((B.coord j).hi ^ (if i = j then 2 else 1) -
          (B.coord j).lo ^ (if i = j then 2 else 1)) := by
  have hBmeas : MeasurableSet B.set := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [← MeasureTheory.integral_indicator hBmeas, indicator_box_coord_mul,
    MeasureTheory.integral_fin_nat_prod_eq_prod]
  have hfactor : ∀ j : Fin d,
      (∫ t : ℝ, (Set.Icc (B.coord j).lo (B.coord j).hi).indicator
        (fun s ↦ if i = j then c * s else 1) t ∂MeasureTheory.volume) =
        (if i = j then (1 / 2 : ℝ) * c else 1) *
          ((B.coord j).hi ^ (if i = j then 2 else 1) -
            (B.coord j).lo ^ (if i = j then 2 else 1)) := fun j ↦ by
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; exact integral_indicator_Icc_const_mul _ _ _ (B.coord j).le
    · simp only [hij, ↓reduceIte, one_mul, pow_one]
      exact integral_indicator_Icc_one _ _ (B.coord j).le
  simp_rw [hfactor, Finset.prod_mul_distrib, prod_ite_single i (fun _ ↦ (1 / 2 : ℝ) * c)]

private lemma integral_box_const {d : ℕ} (B : RealBox d) (c : ℝ) :
    ∫ _ in B.set, c ∂(MeasureTheory.Measure.pi fun _ : Fin d ↦ MeasureTheory.volume) =
      c * B.volume := by
  have hBmeas : MeasurableSet B.set := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [← MeasureTheory.integral_indicator hBmeas, indicator_box_const,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_fin_nat_prod_eq_prod]
  congr 1; rw [RealBox.volume_def]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [integral_indicator_Icc_one _ _ (B.coord j).le, RealInterval.wid_def]

/-- Exact multi-dimensional Lebesgue integral of an affine function `L` over `B.set` with
respect to product Lebesgue measure, in expanded polynomial form. -/
theorem integral_eval_set_eq_boxIntegralFormula (L : AffineBound d) (B : RealBox d) :
    ∫ x in B.set, L.eval x
      ∂(MeasureTheory.Measure.pi fun _ : Fin d ↦ MeasureTheory.volume) =
      L.boxIntegralFormula B := by
  let μ : MeasureTheory.Measure (Fin d → ℝ) :=
    MeasureTheory.Measure.pi fun _ : Fin d ↦ MeasureTheory.volume
  have hBmeas : MeasurableSet B.set := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hterm_intOn : ∀ i : Fin d, MeasureTheory.IntegrableOn (fun x ↦ L.coeff i * x i) B.set μ :=
    fun i ↦ (MeasureTheory.integrable_indicator_iff hBmeas).mp (integrable_box_coord_mul B _ i)
  have hoff_intOn : MeasureTheory.IntegrableOn (fun _ : Fin d → ℝ ↦ L.offset) B.set μ := by
    rw [← MeasureTheory.integrable_indicator_iff hBmeas, indicator_box_const]
    exact (MeasureTheory.Integrable.fin_nat_prod fun j ↦
      integrable_indicator_Icc_one _ _).const_mul L.offset
  rw [show (fun x ↦ L.eval x) = fun x ↦ (∑ i : Fin d, L.coeff i * x i) + L.offset from
      funext L.eval_apply,
    MeasureTheory.integral_add
      (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hterm_intOn i) hoff_intOn,
    MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hterm_intOn i,
    show (∑ i : Fin d, ∫ x in B.set, L.coeff i * x i ∂μ) =
      ∑ i : Fin d, (1 / 2 : ℝ) * L.coeff i * ∏ j : Fin d,
        ((B.coord j).hi ^ (if i = j then 2 else 1) -
          (B.coord j).lo ^ (if i = j then 2 else 1)) from
      Finset.sum_congr rfl fun i _ ↦ integral_box_coord_mul B (L.coeff i) i,
    integral_box_const, boxIntegralFormula]

/-- Exact multi-dimensional Lebesgue integral of an affine function `L` over `B.set` with
respect to product Lebesgue measure, in simplified midpoint form `B.volume * L.eval B.mid`. -/
theorem integral_eval_set_eq_simplified (L : AffineBound d) (B : RealBox d) :
    ∫ x in B.set, L.eval x
      ∂(MeasureTheory.Measure.pi fun _ : Fin d ↦ MeasureTheory.volume) =
      B.volume * L.eval B.mid := by
  rw [L.integral_eval_set_eq_boxIntegralFormula B, L.boxIntegralFormula_eq_simplified B,
    boxIntegralSimplified]

end AffineBound

/-! ### Non-vacuity and positive/negative benchmark witnesses -/

/-- Non-vacuity and positive/negative sanity witnesses on a non-degenerate 2D box
`[1, 3] × [2, 6]` and affine function `x ↦ 2 * x₀ + 3 * x₁ + 1`: witnesses interior membership,
exterior non-membership, positive volume, exact `maxWidth = 4`, exact box integral `136`,
positive `verifyGt` certification (`δ = 8`), and all-depth `verifyGt` refutation (`δ = 10`). -/
private theorem exists_realBox_and_verifyGt_witnesses :
    ∃ (B : RealBox 2) (L : AffineBound 2) (F : RealBox 2 → RealInterval)
      (xIn xOut : Fin 2 → ℝ),
      B.mem xIn ∧ ¬ B.mem xOut ∧ 0 < B.volume ∧ B.maxWidth = 4 ∧
      L.boxIntegralFormula B = 136 ∧ L.boxIntegralSimplified B = 136 ∧
      (∀ B' x, B'.mem x → (F B').mem (L.eval x)) ∧
      B.verifyGt F 8 0 = true ∧ (∀ depth : ℕ, B.verifyGt F 10 depth = false) := by
  let I₀ : RealInterval := ⟨1, 3, by norm_num⟩
  let I₁ : RealInterval := ⟨2, 6, by norm_num⟩
  let B : RealBox 2 := ⟨fun i ↦ if i = 0 then I₀ else I₁⟩
  let L : AffineBound 2 := ⟨fun i ↦ if i = 0 then 2 else 3, 1⟩
  let F : RealBox 2 → RealInterval :=
    fun B' ↦ ((B'.coord 0).smul 2).add (((B'.coord 1).smul 3).add (RealInterval.singleton 1))
  have hsound : ∀ B' x, B'.mem x → (F B').mem (L.eval x) := fun B' x hx ↦ by
    rw [show L.eval x = 2 * x 0 + (3 * x 1 + 1) by
      simp [AffineBound.eval_apply, Fin.sum_univ_two, L]; ring]
    exact RealInterval.mem_add (RealInterval.mem_smul (hx 0))
      (RealInterval.mem_add (RealInterval.mem_smul (hx 1)) (by simp))
  have hsimp : L.boxIntegralSimplified B = 136 := by
    rw [AffineBound.boxIntegralSimplified]
    simp [RealBox.volume_def, RealBox.mid_apply, AffineBound.eval_apply,
      B, L, I₀, I₁, RealInterval.wid_def, RealInterval.mid_def]; norm_num
  refine ⟨B, L, F, fun i ↦ if i = 0 then 2 else 4, fun i ↦ if i = 0 then 0 else 4,
    ?_, ?_, ?_, ?_, (L.boxIntegralFormula_eq_simplified B).trans hsimp, hsimp, hsound, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [B, I₀, I₁, RealInterval.mem_def] <;> norm_num
  · intro h; have h0 := h 0; simp [B, I₀, RealInterval.mem_def] at h0; norm_num at h0
  · rw [RealBox.volume_pos_iff]; intro i; fin_cases i
    · simp [B, I₀]
    · simp [B, I₁]; norm_num
  · refine _root_.le_antisymm ?_ ?_
    · rw [RealBox.maxWidth_le_iff (by norm_num)]
      intro i; fin_cases i <;> simp [B, I₀, I₁, RealInterval.wid_def] <;> norm_num
    · have h1 := B.wid_le_maxWidth 1; simp [B, I₁, RealInterval.wid_def] at h1; linarith
  · rw [RealBox.verifyGt, decide_eq_true_eq]; simp [F, B, I₀, I₁]; norm_num
  · intro depth; by_contra hne
    have hxMin : B.mem fun i ↦ if i = 0 then 1 else 2 := fun i ↦ by
      fin_cases i
      · simp [B, I₀, RealInterval.mem_def]
      · simp [B, I₁, RealInterval.mem_def]; norm_num
    have hgt := RealBox.forall_lt_of_verifyGt (fun B' _ ↦ hsound B')
      (Bool.eq_true_of_not_eq_false hne) _ hxMin
    simp [AffineBound.eval_apply, Fin.sum_univ_two, L] at hgt; norm_num at hgt

end

end PaperLib.NumericalAnalysis
