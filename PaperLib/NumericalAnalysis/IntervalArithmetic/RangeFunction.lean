module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.Box2D

/-!
# Interval Range Functions, Convergence Orders, and the Cornelius–Lohner Framework

Definitions of global, localized, bounded, and square-restricted interval range functions in one
and two dimensions, root-exclusion certification, Hausdorff order-`m` convergence, and the
Cornelius–Lohner and generalized Cornelius–Lohner enclosure theorems on compact connected domains,
formalized under standard Lean axioms.

## Main declarations

- `NumericalAnalysis.IsRangeFunctionOn1D`, `NumericalAnalysis.IsRangeFunction1D`,
  `NumericalAnalysis.IsBoundedRangeFunctionOn1D`, `NumericalAnalysis.HasConvergenceOrder1D`,
  `NumericalAnalysis.IsRangeFunctionOn2D`, `NumericalAnalysis.IsRangeFunction2D`,
  `NumericalAnalysis.IsBoundedRangeFunctionOn2D`, `NumericalAnalysis.HasConvergenceOrder2D`,
  `NumericalAnalysis.IsSquareRangeFunctionOn2D`, `NumericalAnalysis.HasSquareConvergenceOrder2D`,
  `NumericalAnalysis.ne_zero_of_not_mem_zero_1D`, `NumericalAnalysis.ne_zero_of_not_mem_zero_2D`.
- `NumericalAnalysis.add_range_subset`, `NumericalAnalysis.hausdorffDist_image_add_toSet_le`,
  `NumericalAnalysis.hausdorffDist_add_range_on`,
  `NumericalAnalysis.hausdorffDist_ofBddNonempty_add_range_on`,
  `NumericalAnalysis.RealInterval.hullRange1D`, `NumericalAnalysis.RealInterval.hullRange2D`,
  `NumericalAnalysis.hausdorffDist_add_range1D`,
  `NumericalAnalysis.hausdorffDist_exact_add_range1D`,
  `NumericalAnalysis.hausdorffDist_hull_add_range1D`, `NumericalAnalysis.hausdorffDist_add_range2D`,
  `NumericalAnalysis.hausdorffDist_exact_add_range2D`,
  `NumericalAnalysis.hausdorffDist_hull_add_range2D`,
  `NumericalAnalysis.hausdorffDist_add_squareRange2D`,
  `NumericalAnalysis.hasConvergenceOrder1D_of_generalizedCL`,
  `NumericalAnalysis.hasConvergenceOrder2D_of_generalizedCL`,
  `NumericalAnalysis.hasSquareConvergenceOrder2D_of_generalizedCL`.
- `NumericalAnalysis.quadTaylorRange1D`,
  `NumericalAnalysis.hasConvergenceOrder1D_quadTaylorRange1D`,
  `NumericalAnalysis.hausdorffDist_quad_sharp_unitInterval`,
  `NumericalAnalysis.bivTaylorRange2D`, `NumericalAnalysis.hasConvergenceOrder2D_bivTaylorRange2D`,
  `NumericalAnalysis.hasSquareConvergenceOrder2D_bivTaylorRange2D`.
-/

public section

open scoped Pointwise

namespace NumericalAnalysis

noncomputable section

/-! ### Part 1: Range functions, convergence orders, and root exclusion -/

/-- `F` is a 1D range function for `f` on subintervals of `I₀`. -/
def IsRangeFunctionOn1D (I₀ : RealInterval) (f : ℝ → ℝ) (F : RealInterval → RealInterval) :
    Prop := ∀ I : RealInterval, I.subset I₀ → f '' I.toSet ⊆ (F I).toSet

theorem isRangeFunctionOn1D_def (I₀ : RealInterval) (f : ℝ → ℝ)
    (F : RealInterval → RealInterval) :
    IsRangeFunctionOn1D I₀ f F ↔ ∀ I : RealInterval, I.subset I₀ → f '' I.toSet ⊆ (F I).toSet := by
  rfl

@[simp, grind =] theorem isRangeFunctionOn1D_iff {I₀ : RealInterval} {f : ℝ → ℝ}
    {F : RealInterval → RealInterval} :
    IsRangeFunctionOn1D I₀ f F ↔ ∀ I : RealInterval, I.subset I₀ → f '' I.toSet ⊆ (F I).toSet := by
  rfl

/-- `F` is a global 1D range function for `f`. -/
def IsRangeFunction1D (f : ℝ → ℝ) (F : RealInterval → RealInterval) : Prop :=
  ∀ I : RealInterval, f '' I.toSet ⊆ (F I).toSet

theorem isRangeFunction1D_def (f : ℝ → ℝ) (F : RealInterval → RealInterval) :
    IsRangeFunction1D f F ↔ ∀ I : RealInterval, f '' I.toSet ⊆ (F I).toSet := by rfl

@[simp, grind =] theorem isRangeFunction1D_iff {f : ℝ → ℝ} {F : RealInterval → RealInterval} :
    IsRangeFunction1D f F ↔ ∀ I : RealInterval, f '' I.toSet ⊆ (F I).toSet := by rfl

/-- Every global 1D range function restricts to a range function on any domain `I₀`. -/
theorem IsRangeFunction1D.isRangeFunctionOn1D {f : ℝ → ℝ} {F : RealInterval → RealInterval}
    (hF : IsRangeFunction1D f F) (I₀ : RealInterval) : IsRangeFunctionOn1D I₀ f F :=
  fun I _ ↦ hF I

/-- `F` is a uniformly bounded 1D range function for `f` on `I₀`. -/
def IsBoundedRangeFunctionOn1D (I₀ : RealInterval) (f : ℝ → ℝ)
    (F : RealInterval → RealInterval) : Prop :=
  IsRangeFunctionOn1D I₀ f F ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ I : RealInterval, I.subset I₀ → (F I).mag ≤ M

theorem isBoundedRangeFunctionOn1D_def (I₀ : RealInterval) (f : ℝ → ℝ)
    (F : RealInterval → RealInterval) :
    IsBoundedRangeFunctionOn1D I₀ f F ↔ IsRangeFunctionOn1D I₀ f F ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ I : RealInterval, I.subset I₀ → (F I).mag ≤ M := by rfl

@[simp, grind =] theorem isBoundedRangeFunctionOn1D_iff {I₀ : RealInterval} {f : ℝ → ℝ}
    {F : RealInterval → RealInterval} :
    IsBoundedRangeFunctionOn1D I₀ f F ↔ IsRangeFunctionOn1D I₀ f F ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ I : RealInterval, I.subset I₀ → (F I).mag ≤ M := by rfl

/-- `F` has Hausdorff convergence order `m` for `f` on subintervals of `I₀`. -/
def HasConvergenceOrder1D (m : ℕ) (I₀ : RealInterval) (f : ℝ → ℝ)
    (F : RealInterval → RealInterval) : Prop :=
  IsRangeFunctionOn1D I₀ f F ∧ ∃ C : ℝ, 0 < C ∧ ∀ I : RealInterval, I.subset I₀ →
    Metric.hausdorffDist (f '' I.toSet) (F I).toSet ≤ C * I.wid ^ m

theorem hasConvergenceOrder1D_def (m : ℕ) (I₀ : RealInterval) (f : ℝ → ℝ)
    (F : RealInterval → RealInterval) :
    HasConvergenceOrder1D m I₀ f F ↔ IsRangeFunctionOn1D I₀ f F ∧
      ∃ C : ℝ, 0 < C ∧ ∀ I : RealInterval, I.subset I₀ →
        Metric.hausdorffDist (f '' I.toSet) (F I).toSet ≤ C * I.wid ^ m := by rfl

@[simp, grind =] theorem hasConvergenceOrder1D_iff {m : ℕ} {I₀ : RealInterval} {f : ℝ → ℝ}
    {F : RealInterval → RealInterval} :
    HasConvergenceOrder1D m I₀ f F ↔ IsRangeFunctionOn1D I₀ f F ∧
      ∃ C : ℝ, 0 < C ∧ ∀ I : RealInterval, I.subset I₀ →
        Metric.hausdorffDist (f '' I.toSet) (F I).toSet ≤ C * I.wid ^ m := by rfl

/-- `F` is a 2D range function for `f` on subboxes of `B₀`. -/
def IsRangeFunctionOn2D (B₀ : Box2D) (f : ℝ × ℝ → ℝ) (F : Box2D → RealInterval) : Prop :=
  ∀ B : Box2D, B.subset B₀ → f '' B.toSet ⊆ (F B).toSet

theorem isRangeFunctionOn2D_def (B₀ : Box2D) (f : ℝ × ℝ → ℝ) (F : Box2D → RealInterval) :
    IsRangeFunctionOn2D B₀ f F ↔ ∀ B : Box2D, B.subset B₀ → f '' B.toSet ⊆ (F B).toSet := by rfl

@[simp, grind =] theorem isRangeFunctionOn2D_iff {B₀ : Box2D} {f : ℝ × ℝ → ℝ}
    {F : Box2D → RealInterval} :
    IsRangeFunctionOn2D B₀ f F ↔ ∀ B : Box2D, B.subset B₀ → f '' B.toSet ⊆ (F B).toSet := by rfl

/-- `F` is a global 2D range function for `f`. -/
def IsRangeFunction2D (f : ℝ × ℝ → ℝ) (F : Box2D → RealInterval) : Prop :=
  ∀ B : Box2D, f '' B.toSet ⊆ (F B).toSet

theorem isRangeFunction2D_def (f : ℝ × ℝ → ℝ) (F : Box2D → RealInterval) :
    IsRangeFunction2D f F ↔ ∀ B : Box2D, f '' B.toSet ⊆ (F B).toSet := by rfl

@[simp, grind =] theorem isRangeFunction2D_iff {f : ℝ × ℝ → ℝ} {F : Box2D → RealInterval} :
    IsRangeFunction2D f F ↔ ∀ B : Box2D, f '' B.toSet ⊆ (F B).toSet := by rfl

/-- Every global 2D range function restricts to a range function on any domain box `B₀`. -/
theorem IsRangeFunction2D.isRangeFunctionOn2D {f : ℝ × ℝ → ℝ} {F : Box2D → RealInterval}
    (hF : IsRangeFunction2D f F) (B₀ : Box2D) : IsRangeFunctionOn2D B₀ f F :=
  fun B _ ↦ hF B

/-- `F` is a uniformly bounded 2D range function for `f` on `B₀`. -/
def IsBoundedRangeFunctionOn2D (B₀ : Box2D) (f : ℝ × ℝ → ℝ) (F : Box2D → RealInterval) : Prop :=
  IsRangeFunctionOn2D B₀ f F ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ B : Box2D, B.subset B₀ → (F B).mag ≤ M

theorem isBoundedRangeFunctionOn2D_def (B₀ : Box2D) (f : ℝ × ℝ → ℝ) (F : Box2D → RealInterval) :
    IsBoundedRangeFunctionOn2D B₀ f F ↔ IsRangeFunctionOn2D B₀ f F ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ B : Box2D, B.subset B₀ → (F B).mag ≤ M := by rfl

@[simp, grind =] theorem isBoundedRangeFunctionOn2D_iff {B₀ : Box2D} {f : ℝ × ℝ → ℝ}
    {F : Box2D → RealInterval} :
    IsBoundedRangeFunctionOn2D B₀ f F ↔ IsRangeFunctionOn2D B₀ f F ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ B : Box2D, B.subset B₀ → (F B).mag ≤ M := by rfl

/-- Every continuous bivariate function has bounded exact range on subboxes of `B₀`. -/
theorem isBoundedRangeFunctionOn2D_of_continuousOn {B₀ : Box2D} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f B₀.toSet) {F : Box2D → RealInterval}
    (hF : ∀ (B : Box2D) (hB : B.subset B₀), F B =
      RealInterval.exactRange2D f B (hf.mono ((Box2D.subset_iff_toSet B B₀).mp hB))) :
    IsBoundedRangeFunctionOn2D B₀ f F := by
  refine ⟨fun B hB ↦ ?_, supNormOn2D f B₀, supNormOn2D_nonneg hf, fun B hB ↦ ?_⟩
  · rw [hF B hB, RealInterval.exactRange2D_toSet]
  · rw [hF B hB, ← supNormOn2D_eq_exactRange2D_mag]
    exact supNormOn2D_mono_of_subset hf hB

/-- `F` has Hausdorff convergence order `m` for `f` on all subboxes of `B₀`. -/
def HasConvergenceOrder2D (m : ℕ) (B₀ : Box2D) (f : ℝ × ℝ → ℝ)
    (F : Box2D → RealInterval) : Prop :=
  IsRangeFunctionOn2D B₀ f F ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : Box2D, B.subset B₀ →
    Metric.hausdorffDist (f '' B.toSet) (F B).toSet ≤ C * B.wid ^ m

theorem hasConvergenceOrder2D_def (m : ℕ) (B₀ : Box2D) (f : ℝ × ℝ → ℝ)
    (F : Box2D → RealInterval) :
    HasConvergenceOrder2D m B₀ f F ↔ IsRangeFunctionOn2D B₀ f F ∧
      ∃ C : ℝ, 0 < C ∧ ∀ B : Box2D, B.subset B₀ →
        Metric.hausdorffDist (f '' B.toSet) (F B).toSet ≤ C * B.wid ^ m := by rfl

@[simp, grind =] theorem hasConvergenceOrder2D_iff {m : ℕ} {B₀ : Box2D} {f : ℝ × ℝ → ℝ}
    {F : Box2D → RealInterval} :
    HasConvergenceOrder2D m B₀ f F ↔ IsRangeFunctionOn2D B₀ f F ∧
      ∃ C : ℝ, 0 < C ∧ ∀ B : Box2D, B.subset B₀ →
        Metric.hausdorffDist (f '' B.toSet) (F B).toSet ≤ C * B.wid ^ m := by rfl

/-- `F` is a 2D range function for `f` restricted to square subboxes of `B₀`. -/
def IsSquareRangeFunctionOn2D (B₀ : Box2D) (f : ℝ × ℝ → ℝ) (F : Box2D → RealInterval) : Prop :=
  ∀ B : Box2D, B.IsSquare → B.subset B₀ → f '' B.toSet ⊆ (F B).toSet

theorem isSquareRangeFunctionOn2D_def (B₀ : Box2D) (f : ℝ × ℝ → ℝ) (F : Box2D → RealInterval) :
    IsSquareRangeFunctionOn2D B₀ f F ↔
      ∀ B : Box2D, B.IsSquare → B.subset B₀ → f '' B.toSet ⊆ (F B).toSet := by rfl

@[simp, grind =] theorem isSquareRangeFunctionOn2D_iff {B₀ : Box2D} {f : ℝ × ℝ → ℝ}
    {F : Box2D → RealInterval} :
    IsSquareRangeFunctionOn2D B₀ f F ↔
      ∀ B : Box2D, B.IsSquare → B.subset B₀ → f '' B.toSet ⊆ (F B).toSet := by rfl

/-- Every full-box 2D range function on `B₀` restricts to a square-box range function on `B₀`. -/
theorem IsRangeFunctionOn2D.isSquareRangeFunctionOn2D {B₀ : Box2D} {f : ℝ × ℝ → ℝ}
    {F : Box2D → RealInterval} (hF : IsRangeFunctionOn2D B₀ f F) :
    IsSquareRangeFunctionOn2D B₀ f F :=
  fun B _ hB ↦ hF B hB

/-- `F` has Hausdorff convergence order `m` for `f` on square subboxes of `B₀`. -/
def HasSquareConvergenceOrder2D (m : ℕ) (B₀ : Box2D) (f : ℝ × ℝ → ℝ)
    (F : Box2D → RealInterval) : Prop :=
  IsSquareRangeFunctionOn2D B₀ f F ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : Box2D, B.IsSquare → B.subset B₀ →
    Metric.hausdorffDist (f '' B.toSet) (F B).toSet ≤ C * B.wid ^ m

theorem hasSquareConvergenceOrder2D_def (m : ℕ) (B₀ : Box2D) (f : ℝ × ℝ → ℝ)
    (F : Box2D → RealInterval) :
    HasSquareConvergenceOrder2D m B₀ f F ↔ IsSquareRangeFunctionOn2D B₀ f F ∧
      ∃ C : ℝ, 0 < C ∧ ∀ B : Box2D, B.IsSquare → B.subset B₀ →
        Metric.hausdorffDist (f '' B.toSet) (F B).toSet ≤ C * B.wid ^ m := by rfl

@[simp, grind =] theorem hasSquareConvergenceOrder2D_iff {m : ℕ} {B₀ : Box2D} {f : ℝ × ℝ → ℝ}
    {F : Box2D → RealInterval} :
    HasSquareConvergenceOrder2D m B₀ f F ↔ IsSquareRangeFunctionOn2D B₀ f F ∧
      ∃ C : ℝ, 0 < C ∧ ∀ B : Box2D, B.IsSquare → B.subset B₀ →
        Metric.hausdorffDist (f '' B.toSet) (F B).toSet ≤ C * B.wid ^ m := by rfl

/-- Convergence order `m` on all subboxes of `B₀` implies convergence order `m` on square
subboxes of `B₀`. -/
theorem HasConvergenceOrder2D.hasSquareConvergenceOrder2D {m : ℕ} {B₀ : Box2D}
    {f : ℝ × ℝ → ℝ} {F : Box2D → RealInterval} (hF : HasConvergenceOrder2D m B₀ f F) :
    HasSquareConvergenceOrder2D m B₀ f F := by
  rcases hF with ⟨hrange, C, hC, hbound⟩
  exact ⟨hrange.isSquareRangeFunctionOn2D, C, hC, fun B _ hB ↦ hbound B hB⟩

/-- 1D root exclusion: if `f '' I.toSet ⊆ Y.toSet` and `0 ∉ Y.toSet`, then `f` has no zeros on
`I.toSet`. -/
theorem ne_zero_of_not_mem_zero_1D {I Y : RealInterval} {f : ℝ → ℝ}
    (hY : f '' I.toSet ⊆ Y.toSet) (h0 : (0 : ℝ) ∉ Y.toSet) {x : ℝ} (hx : x ∈ I.toSet) :
    f x ≠ 0 :=
  fun hfx ↦ h0 (hfx ▸ hY (Set.mem_image_of_mem f hx))

/-- 2D root exclusion: if `f '' B.toSet ⊆ Y.toSet` and `0 ∉ Y.toSet`, then `f` has no zeros on
`B.toSet`. -/
theorem ne_zero_of_not_mem_zero_2D {B : Box2D} {Y : RealInterval} {f : ℝ × ℝ → ℝ}
    (hY : f '' B.toSet ⊆ Y.toSet) (h0 : (0 : ℝ) ∉ Y.toSet) {p : ℝ × ℝ} (hp : p ∈ B.toSet) :
    f p ≠ 0 :=
  fun hfp ↦ h0 (hfp ▸ hY (Set.mem_image_of_mem f hp))

/-- Root exclusion for `IsRangeFunctionOn1D` on any subinterval `I.subset I₀` excluding `0`. -/
theorem IsRangeFunctionOn1D.ne_zero_of_not_mem_zero {I₀ I : RealInterval} {f : ℝ → ℝ}
    {F : RealInterval → RealInterval} (hF : IsRangeFunctionOn1D I₀ f F)
    (hI : I.subset I₀) (h0 : (0 : ℝ) ∉ (F I).toSet) {x : ℝ} (hx : x ∈ I.toSet) : f x ≠ 0 :=
  ne_zero_of_not_mem_zero_1D (hF I hI) h0 hx

/-- Root exclusion for `IsRangeFunctionOn2D` on any subbox `B.subset B₀` excluding `0`. -/
theorem IsRangeFunctionOn2D.ne_zero_of_not_mem_zero {B₀ B : Box2D} {f : ℝ × ℝ → ℝ}
    {F : Box2D → RealInterval} (hF : IsRangeFunctionOn2D B₀ f F)
    (hB : B.subset B₀) (h0 : (0 : ℝ) ∉ (F B).toSet) {p : ℝ × ℝ} (hp : p ∈ B.toSet) : f p ≠ 0 :=
  ne_zero_of_not_mem_zero_2D (hF B hB) h0 hp

/-- Root exclusion for `IsSquareRangeFunctionOn2D` on any square subbox `B` excluding `0`. -/
theorem IsSquareRangeFunctionOn2D.ne_zero_of_not_mem_zero {B₀ B : Box2D} {f : ℝ × ℝ → ℝ}
    {F : Box2D → RealInterval} (hF : IsSquareRangeFunctionOn2D B₀ f F)
    (hsq : B.IsSquare) (hB : B.subset B₀) (h0 : (0 : ℝ) ∉ (F B).toSet)
    {p : ℝ × ℝ} (hp : p ∈ B.toSet) : f p ≠ 0 :=
  ne_zero_of_not_mem_zero_2D (hF B hsq hB) h0 hp

/-! ### Part 2: Pointwise Generalized Cornelius–Lohner Decomposition Theorem -/

/-- Pointwise enclosure for additive decompositions: if `f x = g x + r x` on `S`,
`g '' S ⊆ G.toSet`, and `r '' S ⊆ R.toSet`, then `f '' S ⊆ (G.add R).toSet`. -/
theorem add_range_subset {α : Type*} {S : Set α} {f g r : α → ℝ} {G R : RealInterval}
    (hdecomp : ∀ x ∈ S, f x = g x + r x) (hG : g '' S ⊆ G.toSet) (hR : r '' S ⊆ R.toSet) :
    f '' S ⊆ (G.add R).toSet := by
  rintro _ ⟨x, hx, rfl⟩
  rw [hdecomp x hx]
  exact RealInterval.mem_add_toSet (hG (Set.mem_image_of_mem g hx))
    (hR (Set.mem_image_of_mem r hx))

/-- Set-level Cornelius–Lohner theorem: if `f x = g x + r x` on `S` and `r '' S ⊆ R.toSet`, then
`Metric.hausdorffDist (f '' S) (g '' S + R.toSet) ≤ R.wid` with no continuity or topological
assumptions on `S`, `f`, `g`, or `r`. -/
theorem hausdorffDist_image_add_toSet_le {α : Type*} {S : Set α} {f g r : α → ℝ}
    {R : RealInterval} (hdecomp : ∀ x ∈ S, f x = g x + r x) (hR : r '' S ⊆ R.toSet) :
    Metric.hausdorffDist (f '' S) (g '' S + R.toSet) ≤ R.wid := by
  refine Metric.hausdorffDist_le_of_mem_dist R.wid_nonneg ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨f x, ?_, by rw [dist_self]; exact R.wid_nonneg⟩
    rw [hdecomp x hx]
    exact Set.add_mem_add (Set.mem_image_of_mem g hx) (hR (Set.mem_image_of_mem r hx))
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, z, hz, rfl⟩
    refine ⟨f x, Set.mem_image_of_mem f hx, ?_⟩
    have hrx : r x ∈ R.toSet := hR (Set.mem_image_of_mem r hx)
    rw [RealInterval.mem_toSet_iff, RealInterval.mem_def] at hz hrx
    rw [hdecomp x hx, Real.dist_eq, R.wid_def, abs_le]
    constructor <;> linarith [hz.1, hz.2, hrx.1, hrx.2]

private lemma hausdorffDist_add_range_le_endpoint_gap {α : Type*} [TopologicalSpace α]
    {S : Set α} (hconn : IsConnected S) (hcomp : IsCompact S) {f g r : α → ℝ}
    (hf : ContinuousOn f S) (hdecomp : ∀ x ∈ S, f x = g x + r x)
    {G R : RealInterval} (hG : g '' S ⊆ G.toSet) (hR : r '' S ⊆ R.toSet) :
    Metric.hausdorffDist (f '' S) (G.add R).toSet ≤
      Max.max (sInf (g '' S) - G.lo) (G.hi - sSup (g '' S)) + R.wid := by
  have hne : S.Nonempty := hconn.nonempty
  have hneF : (f '' S).Nonempty := hne.image f
  have hcompF : IsCompact (f '' S) := hcomp.image_of_continuousOn hf
  have hconnF : IsConnected (f '' S) := hconn.image f hf
  set F := RealInterval.ofBddNonempty (f '' S) hneF hcompF.bddBelow hcompF.bddAbove
  have hFset : F.toSet = f '' S :=
    RealInterval.toSet_ofBddNonempty_of_isConnected_isCompact hconnF hcompF
  have hFsub : F.subset (G.add R) := by
    rw [RealInterval.subset_iff_toSet, hFset]; exact add_range_subset hdecomp hG hR
  rw [← hFset, ← RealInterval.hausdorffDist_eq_metric, RealInterval.hausdorffDist_def]
  have hFlo : F.lo = sInf (f '' S) := RealInterval.ofBddNonempty_lo _ _ _ _
  have hFhi : F.hi = sSup (f '' S) := RealInterval.ofBddNonempty_hi _ _ _ _
  have hsub_def := (RealInterval.subset_def F (G.add R)).mp hFsub
  rw [RealInterval.add_lo, RealInterval.add_hi] at hsub_def ⊢
  have hneG : (g '' S).Nonempty := hne.image g
  have hinf_le : sInf (f '' S) - R.hi ≤ sInf (g '' S) := by
    refine le_csInf hneG ?_
    rintro _ ⟨x, hx, rfl⟩
    have hfx : sInf (f '' S) ≤ f x := csInf_le hcompF.bddBelow (Set.mem_image_of_mem f hx)
    have hrx : r x ≤ R.hi :=
      ((RealInterval.mem_def R (r x)).mp
        ((RealInterval.mem_toSet_iff R (r x)).mp (hR (Set.mem_image_of_mem r hx)))).2
    linarith [hdecomp x hx]
  have hsup_ge : sSup (g '' S) ≤ sSup (f '' S) - R.lo := by
    refine csSup_le hneG ?_
    rintro _ ⟨x, hx, rfl⟩
    have hfx : f x ≤ sSup (f '' S) := le_csSup hcompF.bddAbove (Set.mem_image_of_mem f hx)
    have hrx : R.lo ≤ r x :=
      ((RealInterval.mem_def R (r x)).mp
        ((RealInterval.mem_toSet_iff R (r x)).mp (hR (Set.mem_image_of_mem r hx)))).1
    linarith [hdecomp x hx]
  rw [R.wid_def]
  refine max_le ?_ ?_
  · rw [abs_of_nonneg (by linarith [hsub_def.1]), hFlo]
    linarith [le_max_left (sInf (g '' S) - G.lo) (G.hi - sSup (g '' S))]
  · rw [abs_of_nonpos (by linarith [hsub_def.2]), hFhi]
    linarith [le_max_right (sInf (g '' S) - G.lo) (G.hi - sSup (g '' S))]

/-- Core pointwise Generalized Cornelius–Lohner lemma on a compact connected domain `S`:
if `f` is continuous on `S`, `f x = g x + r x` on `S`, `g '' S ⊆ G.toSet`, and `r '' S ⊆ R.toSet`
(with no continuity requirement on `g` or `r`), then
`Metric.hausdorffDist (f '' S) (G.add R).toSet ≤ Metric.hausdorffDist (g '' S) G.toSet + R.wid`. -/
theorem hausdorffDist_add_range_on {α : Type*} [TopologicalSpace α] {S : Set α}
    (hconn : IsConnected S) (hcomp : IsCompact S) {f g r : α → ℝ}
    (hf : ContinuousOn f S) (hdecomp : ∀ x ∈ S, f x = g x + r x)
    {G R : RealInterval} (hG : g '' S ⊆ G.toSet) (hR : r '' S ⊆ R.toSet) :
    Metric.hausdorffDist (f '' S) (G.add R).toSet ≤
      Metric.hausdorffDist (g '' S) G.toSet + R.wid := by
  refine le_trans (hausdorffDist_add_range_le_endpoint_gap hconn hcomp hf hdecomp hG hR)
    (add_le_add ?_ le_rfl)
  have hneG : (g '' S).Nonempty := hconn.nonempty.image g
  have hbndG : Bornology.IsBounded (g '' S) := G.isCompact_toSet.isBounded.subset hG
  have hfin : Metric.hausdorffEDist G.toSet (g '' S) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded G.nonempty_toSet hneG
      G.isCompact_toSet.isBounded hbndG
  rw [Metric.hausdorffDist_comm]
  refine max_le ?_ ?_
  · refine le_trans ?_
      (Metric.infDist_le_hausdorffDist_of_mem ((RealInterval.mem_toSet_iff G G.lo).mpr G.mem_lo)
        hfin)
    rw [Metric.le_infDist hneG]; intro y hy
    have hyle : sInf (g '' S) ≤ y := csInf_le (G.bddBelow_toSet.mono hG) hy
    rw [Real.dist_eq, abs_sub_comm]
    exact le_trans (by linarith : sInf (g '' S) - G.lo ≤ y - G.lo) (le_abs_self _)
  · refine le_trans ?_
      (Metric.infDist_le_hausdorffDist_of_mem ((RealInterval.mem_toSet_iff G G.hi).mpr G.mem_hi)
        hfin)
    rw [Metric.le_infDist hneG]; intro y hy
    have hyle : y ≤ sSup (g '' S) := le_csSup (G.bddAbove_toSet.mono hG) hy
    rw [Real.dist_eq]
    exact le_trans (by linarith : G.hi - sSup (g '' S) ≤ G.hi - y) (le_abs_self _)

/-- Interval-hull Cornelius–Lohner bound on a compact connected domain `S`: enclosing `g '' S`
in its interval hull `RealInterval.ofBddNonempty (g '' S) hneG hloG hhiG` yields
`Metric.hausdorffDist (f '' S) ((ofBddNonempty (g '' S) ...).add R).toSet ≤ R.wid`
without assuming continuity of `g`. -/
theorem hausdorffDist_ofBddNonempty_add_range_on {α : Type*} [TopologicalSpace α] {S : Set α}
    (hconn : IsConnected S) (hcomp : IsCompact S) {f g r : α → ℝ}
    (hf : ContinuousOn f S) (hdecomp : ∀ x ∈ S, f x = g x + r x)
    {hneG : (g '' S).Nonempty} {hloG : BddBelow (g '' S)} {hhiG : BddAbove (g '' S)}
    {R : RealInterval} (hR : r '' S ⊆ R.toSet) :
    Metric.hausdorffDist (f '' S)
      ((RealInterval.ofBddNonempty (g '' S) hneG hloG hhiG).add R).toSet ≤ R.wid := by
  have hle := hausdorffDist_add_range_le_endpoint_gap hconn hcomp hf hdecomp
    (RealInterval.subset_ofBddNonempty hneG hloG hhiG) hR
  rw [RealInterval.ofBddNonempty_lo, RealInterval.ofBddNonempty_hi, sub_self, sub_self,
    max_self, zero_add] at hle
  exact hle

/-- In any additive decomposition `f = g + r` on compact `S` with `f` continuous on `S` and
`r '' S ⊆ R.toSet`, the image `g '' S` is bounded below. -/
theorem bddBelow_image_of_add_decomp {α : Type*} [TopologicalSpace α] {S : Set α}
    (hcomp : IsCompact S) {f g r : α → ℝ} (hf : ContinuousOn f S)
    (hdecomp : ∀ x ∈ S, f x = g x + r x) {R : RealInterval} (hR : r '' S ⊆ R.toSet) :
    BddBelow (g '' S) := by
  obtain ⟨m, hm⟩ := (hcomp.image_of_continuousOn hf).bddBelow
  refine ⟨m - R.hi, fun _ ⟨x, hx, hgx⟩ ↦ ?_⟩
  have hfx : m ≤ f x := hm (Set.mem_image_of_mem f hx)
  have hrx : r x ≤ R.hi :=
    ((RealInterval.mem_def R (r x)).mp
      ((RealInterval.mem_toSet_iff R (r x)).mp (hR (Set.mem_image_of_mem r hx)))).2
  linarith [hdecomp x hx, hgx]

/-- In any additive decomposition `f = g + r` on compact `S` with `f` continuous on `S` and
`r '' S ⊆ R.toSet`, the image `g '' S` is bounded above. -/
theorem bddAbove_image_of_add_decomp {α : Type*} [TopologicalSpace α] {S : Set α}
    (hcomp : IsCompact S) {f g r : α → ℝ} (hf : ContinuousOn f S)
    (hdecomp : ∀ x ∈ S, f x = g x + r x) {R : RealInterval} (hR : r '' S ⊆ R.toSet) :
    BddAbove (g '' S) := by
  obtain ⟨M, hM⟩ := (hcomp.image_of_continuousOn hf).bddAbove
  refine ⟨M - R.lo, fun _ ⟨x, hx, hgx⟩ ↦ ?_⟩
  have hfx : f x ≤ M := hM (Set.mem_image_of_mem f hx)
  have hrx : R.lo ≤ r x :=
    ((RealInterval.mem_def R (r x)).mp
      ((RealInterval.mem_toSet_iff R (r x)).mp (hR (Set.mem_image_of_mem r hx)))).1
  linarith [hdecomp x hx, hgx]

/-- Interval hull `[sInf (g '' I.toSet), sSup (g '' I.toSet)]` of the auxiliary component `g` in a
1D Cornelius–Lohner decomposition `f x = g x + r x` on `I.toSet`, requiring no continuity on `g`. -/
def RealInterval.hullRange1D (I : RealInterval) {f : ℝ → ℝ} (hf : ContinuousOn f I.toSet)
    (g r : ℝ → ℝ) (hdecomp : ∀ x ∈ I.toSet, f x = g x + r x) (R : RealInterval)
    (hR : r '' I.toSet ⊆ R.toSet) : RealInterval :=
  RealInterval.ofBddNonempty (g '' I.toSet) (I.nonempty_toSet.image g)
    (bddBelow_image_of_add_decomp I.isCompact_toSet hf hdecomp hR)
    (bddAbove_image_of_add_decomp I.isCompact_toSet hf hdecomp hR)

@[simp] theorem RealInterval.hullRange1D_lo (I : RealInterval) {f : ℝ → ℝ}
    (hf : ContinuousOn f I.toSet) (g r : ℝ → ℝ) (hdecomp : ∀ x ∈ I.toSet, f x = g x + r x)
    (R : RealInterval) (hR : r '' I.toSet ⊆ R.toSet) :
    (RealInterval.hullRange1D I hf g r hdecomp R hR).lo = sInf (g '' I.toSet) :=
  RealInterval.ofBddNonempty_lo _ _ _ _

@[simp] theorem RealInterval.hullRange1D_hi (I : RealInterval) {f : ℝ → ℝ}
    (hf : ContinuousOn f I.toSet) (g r : ℝ → ℝ) (hdecomp : ∀ x ∈ I.toSet, f x = g x + r x)
    (R : RealInterval) (hR : r '' I.toSet ⊆ R.toSet) :
    (RealInterval.hullRange1D I hf g r hdecomp R hR).hi = sSup (g '' I.toSet) :=
  RealInterval.ofBddNonempty_hi _ _ _ _

/-- Enclosure `g '' I.toSet ⊆ (RealInterval.hullRange1D ...).toSet`. -/
theorem RealInterval.subset_hullRange1D (I : RealInterval) {f : ℝ → ℝ}
    (hf : ContinuousOn f I.toSet) (g r : ℝ → ℝ) (hdecomp : ∀ x ∈ I.toSet, f x = g x + r x)
    (R : RealInterval) (hR : r '' I.toSet ⊆ R.toSet) :
    g '' I.toSet ⊆ (RealInterval.hullRange1D I hf g r hdecomp R hR).toSet :=
  RealInterval.subset_ofBddNonempty _ _ _

/-- Interval hull `[sInf (g '' B.toSet), sSup (g '' B.toSet)]` of the auxiliary component `g` in a
2D Cornelius–Lohner decomposition `f p = g p + r p` on `B.toSet`, requiring no continuity on `g`. -/
def RealInterval.hullRange2D (B : Box2D) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f B.toSet)
    (g r : ℝ × ℝ → ℝ) (hdecomp : ∀ p ∈ B.toSet, f p = g p + r p) (R : RealInterval)
    (hR : r '' B.toSet ⊆ R.toSet) : RealInterval :=
  RealInterval.ofBddNonempty (g '' B.toSet) (B.nonempty_toSet.image g)
    (bddBelow_image_of_add_decomp B.isCompact_toSet hf hdecomp hR)
    (bddAbove_image_of_add_decomp B.isCompact_toSet hf hdecomp hR)

@[simp] theorem RealInterval.hullRange2D_lo (B : Box2D) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f B.toSet) (g r : ℝ × ℝ → ℝ) (hdecomp : ∀ p ∈ B.toSet, f p = g p + r p)
    (R : RealInterval) (hR : r '' B.toSet ⊆ R.toSet) :
    (RealInterval.hullRange2D B hf g r hdecomp R hR).lo = sInf (g '' B.toSet) :=
  RealInterval.ofBddNonempty_lo _ _ _ _

@[simp] theorem RealInterval.hullRange2D_hi (B : Box2D) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f B.toSet) (g r : ℝ × ℝ → ℝ) (hdecomp : ∀ p ∈ B.toSet, f p = g p + r p)
    (R : RealInterval) (hR : r '' B.toSet ⊆ R.toSet) :
    (RealInterval.hullRange2D B hf g r hdecomp R hR).hi = sSup (g '' B.toSet) :=
  RealInterval.ofBddNonempty_hi _ _ _ _

/-- Enclosure `g '' B.toSet ⊆ (RealInterval.hullRange2D ...).toSet`. -/
theorem RealInterval.subset_hullRange2D (B : Box2D) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f B.toSet) (g r : ℝ × ℝ → ℝ) (hdecomp : ∀ p ∈ B.toSet, f p = g p + r p)
    (R : RealInterval) (hR : r '' B.toSet ⊆ R.toSet) :
    g '' B.toSet ⊆ (RealInterval.hullRange2D B hf g r hdecomp R hR).toSet :=
  RealInterval.subset_ofBddNonempty _ _ _

/-- 1D Generalized Cornelius–Lohner theorem: for `f` continuous on `I.toSet` with `f x = g x + r x`,
`g '' I.toSet ⊆ G.toSet`, and `r '' I.toSet ⊆ R.toSet`, the Hausdorff overestimation of `G.add R`
is bounded by `Metric.hausdorffDist (g '' I.toSet) G.toSet + R.wid`. -/
theorem hausdorffDist_add_range1D {I : RealInterval} {f g r : ℝ → ℝ}
    (hf : ContinuousOn f I.toSet) (hdecomp : ∀ x ∈ I.toSet, f x = g x + r x)
    {G R : RealInterval} (hG : g '' I.toSet ⊆ G.toSet) (hR : r '' I.toSet ⊆ R.toSet) :
    Metric.hausdorffDist (f '' I.toSet) (G.add R).toSet ≤
      Metric.hausdorffDist (g '' I.toSet) G.toSet + R.wid :=
  hausdorffDist_add_range_on I.isConnected_toSet I.isCompact_toSet hf hdecomp hG hR

/-- 1D Cornelius–Lohner theorem with continuous `g`: overestimation of `(exactRange1D g I hg).add R`
is at most `R.wid`. -/
theorem hausdorffDist_exact_add_range1D {I : RealInterval} {f g r : ℝ → ℝ}
    (hf : ContinuousOn f I.toSet) (hg : ContinuousOn g I.toSet)
    (hdecomp : ∀ x ∈ I.toSet, f x = g x + r x) {R : RealInterval} (hR : r '' I.toSet ⊆ R.toSet) :
    Metric.hausdorffDist (f '' I.toSet) ((RealInterval.exactRange1D g I hg).add R).toSet ≤
      R.wid := by
  have hle := hausdorffDist_add_range1D hf hdecomp
    (RealInterval.exactRange1D_toSet g I hg).symm.subset hR
  rwa [RealInterval.exactRange1D_toSet, Metric.hausdorffDist_self_zero, zero_add] at hle

/-- 1D Cornelius–Lohner theorem without continuity on `g`: overestimation of
`(hullRange1D I hf g r hdecomp R hR).add R` is at most `R.wid`. -/
theorem hausdorffDist_hull_add_range1D {I : RealInterval} {f g r : ℝ → ℝ}
    (hf : ContinuousOn f I.toSet) (hdecomp : ∀ x ∈ I.toSet, f x = g x + r x)
    {R : RealInterval} (hR : r '' I.toSet ⊆ R.toSet) :
    Metric.hausdorffDist (f '' I.toSet)
      ((RealInterval.hullRange1D I hf g r hdecomp R hR).add R).toSet ≤ R.wid := by
  have hle := hausdorffDist_add_range_le_endpoint_gap I.isConnected_toSet I.isCompact_toSet
    hf hdecomp (RealInterval.subset_hullRange1D I hf g r hdecomp R hR) hR
  rw [RealInterval.hullRange1D_lo, RealInterval.hullRange1D_hi, sub_self, sub_self,
    max_self, zero_add] at hle
  exact hle

/-- 2D Generalized Cornelius–Lohner theorem on a general box `B : Box2D`. -/
theorem hausdorffDist_add_range2D {B : Box2D} {f g r : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f B.toSet) (hdecomp : ∀ p ∈ B.toSet, f p = g p + r p)
    {G R : RealInterval} (hG : g '' B.toSet ⊆ G.toSet) (hR : r '' B.toSet ⊆ R.toSet) :
    Metric.hausdorffDist (f '' B.toSet) (G.add R).toSet ≤
      Metric.hausdorffDist (g '' B.toSet) G.toSet + R.wid :=
  hausdorffDist_add_range_on B.isConnected_toSet B.isCompact_toSet hf hdecomp hG hR

/-- 2D Cornelius–Lohner theorem with continuous `g` on a general box `B : Box2D`. -/
theorem hausdorffDist_exact_add_range2D {B : Box2D} {f g r : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f B.toSet) (hg : ContinuousOn g B.toSet)
    (hdecomp : ∀ p ∈ B.toSet, f p = g p + r p) {R : RealInterval} (hR : r '' B.toSet ⊆ R.toSet) :
    Metric.hausdorffDist (f '' B.toSet) ((RealInterval.exactRange2D g B hg).add R).toSet ≤
      R.wid := by
  have hle := hausdorffDist_add_range2D hf hdecomp
    (RealInterval.exactRange2D_toSet g B hg).symm.subset hR
  rwa [RealInterval.exactRange2D_toSet, Metric.hausdorffDist_self_zero, zero_add] at hle

/-- 2D Cornelius–Lohner theorem without continuity on `g` via `RealInterval.hullRange2D`. -/
theorem hausdorffDist_hull_add_range2D {B : Box2D} {f g r : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f B.toSet) (hdecomp : ∀ p ∈ B.toSet, f p = g p + r p)
    {R : RealInterval} (hR : r '' B.toSet ⊆ R.toSet) :
    Metric.hausdorffDist (f '' B.toSet)
      ((RealInterval.hullRange2D B hf g r hdecomp R hR).add R).toSet ≤ R.wid := by
  have hle := hausdorffDist_add_range_le_endpoint_gap B.isConnected_toSet B.isCompact_toSet
    hf hdecomp (RealInterval.subset_hullRange2D B hf g r hdecomp R hR) hR
  rw [RealInterval.hullRange2D_lo, RealInterval.hullRange2D_hi, sub_self, sub_self,
    max_self, zero_add] at hle
  exact hle

/-- 2D Generalized Cornelius–Lohner bound specialized to square-box range functions `G` and `R`
on any square subbox `B` of `B₀`. -/
theorem hausdorffDist_add_squareRange2D {B₀ B : Box2D} {f g r : ℝ × ℝ → ℝ}
    {G R : Box2D → RealInterval} (hf : ContinuousOn f B₀.toSet)
    (hdecomp : ∀ p ∈ B₀.toSet, f p = g p + r p)
    (hG : IsSquareRangeFunctionOn2D B₀ g G) (hR : IsSquareRangeFunctionOn2D B₀ r R)
    (hsq : B.IsSquare) (hB : B.subset B₀) :
    Metric.hausdorffDist (f '' B.toSet) ((G B).add (R B)).toSet ≤
      Metric.hausdorffDist (g '' B.toSet) (G B).toSet + (R B).wid := by
  have hset : B.toSet ⊆ B₀.toSet := (Box2D.subset_iff_toSet B B₀).mp hB
  exact hausdorffDist_add_range2D (hf.mono hset) (fun p hp ↦ hdecomp p (hset hp))
    (isSquareRangeFunctionOn2D_iff.mp hG B hsq hB)
    (isSquareRangeFunctionOn2D_iff.mp hR B hsq hB)

/-- 1D convergence-order transfer from a subinterval-indexed Generalized Cornelius–Lohner
decomposition `f x = g I x + r I x` with nonnegative constant `0 ≤ C`. -/
theorem hasConvergenceOrder1D_of_generalizedCL {m : ℕ} {I₀ : RealInterval} {f : ℝ → ℝ}
    {g r : RealInterval → ℝ → ℝ} {G R : RealInterval → RealInterval} {C : ℝ}
    (hf : ContinuousOn f I₀.toSet)
    (hdecomp : ∀ I : RealInterval, I.subset I₀ → ∀ x ∈ I.toSet, f x = g I x + r I x)
    (hG : ∀ I : RealInterval, I.subset I₀ → g I '' I.toSet ⊆ (G I).toSet)
    (hR : ∀ I : RealInterval, I.subset I₀ → r I '' I.toSet ⊆ (R I).toSet) (hC : 0 ≤ C)
    (hbound : ∀ I : RealInterval, I.subset I₀ →
      Metric.hausdorffDist (g I '' I.toSet) (G I).toSet + (R I).wid ≤ C * I.wid ^ m) :
    HasConvergenceOrder1D m I₀ f (fun I ↦ (G I).add (R I)) := by
  rw [hasConvergenceOrder1D_iff]
  refine ⟨isRangeFunctionOn1D_iff.mpr
    fun I hI ↦ add_range_subset (hdecomp I hI) (hG I hI) (hR I hI),
    C + 1, add_pos_of_nonneg_of_pos hC zero_lt_one, fun I hI ↦ ?_⟩
  have hcl := hausdorffDist_add_range1D (hf.mono ((RealInterval.subset_iff_toSet I I₀).mp hI))
    (hdecomp I hI) (hG I hI) (hR I hI)
  linarith [hbound I hI, pow_nonneg I.wid_nonneg m]

/-- 2D full-box convergence-order transfer from a subbox-indexed Generalized Cornelius–Lohner
decomposition `f p = g B p + r B p` with nonnegative constant `0 ≤ C`. -/
theorem hasConvergenceOrder2D_of_generalizedCL {m : ℕ} {B₀ : Box2D} {f : ℝ × ℝ → ℝ}
    {g r : Box2D → ℝ × ℝ → ℝ} {G R : Box2D → RealInterval} {C : ℝ}
    (hf : ContinuousOn f B₀.toSet)
    (hdecomp : ∀ B : Box2D, B.subset B₀ → ∀ p ∈ B.toSet, f p = g B p + r B p)
    (hG : ∀ B : Box2D, B.subset B₀ → g B '' B.toSet ⊆ (G B).toSet)
    (hR : ∀ B : Box2D, B.subset B₀ → r B '' B.toSet ⊆ (R B).toSet) (hC : 0 ≤ C)
    (hbound : ∀ B : Box2D, B.subset B₀ →
      Metric.hausdorffDist (g B '' B.toSet) (G B).toSet + (R B).wid ≤ C * B.wid ^ m) :
    HasConvergenceOrder2D m B₀ f (fun B ↦ (G B).add (R B)) := by
  rw [hasConvergenceOrder2D_iff]
  refine ⟨isRangeFunctionOn2D_iff.mpr
    fun B hB ↦ add_range_subset (hdecomp B hB) (hG B hB) (hR B hB),
    C + 1, add_pos_of_nonneg_of_pos hC zero_lt_one, fun B hB ↦ ?_⟩
  have hcl := hausdorffDist_add_range2D (hf.mono ((Box2D.subset_iff_toSet B B₀).mp hB))
    (hdecomp B hB) (hG B hB) (hR B hB)
  linarith [hbound B hB, pow_nonneg B.wid_nonneg m]

/-- 2D square-box convergence-order transfer from a square-subbox-indexed Generalized
Cornelius–Lohner decomposition `f p = g B p + r B p` with nonnegative constant `0 ≤ C`. -/
theorem hasSquareConvergenceOrder2D_of_generalizedCL {m : ℕ} {B₀ : Box2D} {f : ℝ × ℝ → ℝ}
    {g r : Box2D → ℝ × ℝ → ℝ} {G R : Box2D → RealInterval} {C : ℝ}
    (hf : ContinuousOn f B₀.toSet)
    (hdecomp : ∀ B : Box2D, B.IsSquare → B.subset B₀ → ∀ p ∈ B.toSet, f p = g B p + r B p)
    (hG : ∀ B : Box2D, B.IsSquare → B.subset B₀ → g B '' B.toSet ⊆ (G B).toSet)
    (hR : ∀ B : Box2D, B.IsSquare → B.subset B₀ → r B '' B.toSet ⊆ (R B).toSet) (hC : 0 ≤ C)
    (hbound : ∀ B : Box2D, B.IsSquare → B.subset B₀ →
      Metric.hausdorffDist (g B '' B.toSet) (G B).toSet + (R B).wid ≤ C * B.wid ^ m) :
    HasSquareConvergenceOrder2D m B₀ f (fun B ↦ (G B).add (R B)) := by
  rw [hasSquareConvergenceOrder2D_iff]
  refine ⟨isSquareRangeFunctionOn2D_iff.mpr
    fun B hsq hB ↦ add_range_subset (hdecomp B hsq hB) (hG B hsq hB) (hR B hsq hB),
    C + 1, add_pos_of_nonneg_of_pos hC zero_lt_one, fun B hsq hB ↦ ?_⟩
  have hcl := hausdorffDist_add_range2D (hf.mono ((Box2D.subset_iff_toSet B B₀).mp hB))
    (hdecomp B hsq hB) (hG B hsq hB) (hR B hsq hB)
  linarith [hbound B hsq hB, pow_nonneg B.wid_nonneg m]

/-! ### Part 3: Concrete non-vacuity and sharpness witnesses -/

private lemma linear_taylor_sq_image_eq (I : RealInterval) :
    (fun x ↦ I.mid ^ 2 + 2 * I.mid * (x - I.mid)) '' I.toSet =
      (RealInterval.ofMidRad (I.mid ^ 2) (2 * |I.mid| * I.rad)
        (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg I.mid)) I.rad_nonneg)).toSet := by
  ext y
  rw [RealInterval.mem_toSet_iff, RealInterval.mem_ofMidRad_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [RealInterval.mem_toSet_iff] at hx
    have hrad : |x - I.mid| ≤ I.rad := RealInterval.abs_sub_mid_le_rad hx
    have hid : I.mid ^ 2 + 2 * I.mid * (x - I.mid) - I.mid ^ 2 = 2 * I.mid * (x - I.mid) := by
      ring
    rw [hid, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hrad (mul_nonneg (by norm_num) (abs_nonneg I.mid))
  · intro hy
    by_cases hm : I.mid = 0
    · refine ⟨I.mid, I.mem_mid, ?_⟩
      rw [hm] at hy ⊢
      have hy0 : |y - 0 ^ 2| ≤ 0 := by simpa using hy
      linarith [abs_nonneg (y - 0 ^ 2), abs_le.mp hy0]
    · refine ⟨I.mid + (y - I.mid ^ 2) / (2 * I.mid), ?_, by field_simp [hm]; ring⟩
      rw [RealInterval.mem_toSet_iff, RealInterval.mem_iff_abs_sub_mid_le_rad]
      have hsub : I.mid + (y - I.mid ^ 2) / (2 * I.mid) - I.mid =
          (y - I.mid ^ 2) / (2 * I.mid) := by ring
      have hpos : 0 < 2 * |I.mid| := mul_pos (by norm_num) (abs_pos.mpr hm)
      rw [hsub, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ hpos]
      linarith

/-- Concrete centered quadratic Taylor range function for `x ↦ x ^ 2`:
`[m^2 - 2|m|r, m^2 + 2|m|r] + [0, r^2]`. -/
def quadTaylorRange1D (I : RealInterval) : RealInterval :=
  (RealInterval.ofMidRad (I.mid ^ 2) (2 * |I.mid| * I.rad)
    (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg I.mid)) I.rad_nonneg)).add
    ⟨0, I.rad ^ 2, sq_nonneg I.rad⟩

@[simp] theorem quadTaylorRange1D_apply (I : RealInterval) :
    quadTaylorRange1D I =
      (RealInterval.ofMidRad (I.mid ^ 2) (2 * |I.mid| * I.rad)
        (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg I.mid)) I.rad_nonneg)).add
        ⟨0, I.rad ^ 2, sq_nonneg I.rad⟩ := by rfl

/-- Non-vacuity witness: `quadTaylorRange1D` achieves quadratic convergence order `m = 2` for
`x ↦ x ^ 2` on `unitInterval = [-1, 1]` via `hasConvergenceOrder1D_of_generalizedCL`. -/
theorem hasConvergenceOrder1D_quadTaylorRange1D :
    HasConvergenceOrder1D 2 RealInterval.unitInterval (fun x ↦ x ^ 2) quadTaylorRange1D := by
  refine hasConvergenceOrder1D_of_generalizedCL
    (g := fun I x ↦ I.mid ^ 2 + 2 * I.mid * (x - I.mid)) (r := fun I x ↦ (x - I.mid) ^ 2)
    (G := fun I ↦ RealInterval.ofMidRad (I.mid ^ 2) (2 * |I.mid| * I.rad)
      (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg I.mid)) I.rad_nonneg))
    (R := fun I ↦ ⟨0, I.rad ^ 2, sq_nonneg I.rad⟩) (C := 1 / 4) (continuous_pow 2).continuousOn
    (fun I _ x _ ↦ by ring) (fun I _ ↦ (linear_taylor_sq_image_eq I).subset)
    (fun I _ ↦ ?_) (by norm_num) (fun I _ ↦ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    rw [RealInterval.mem_toSet_iff] at hx
    have hrad := abs_le.mp (RealInterval.abs_sub_mid_le_rad hx)
    rw [RealInterval.mem_toSet_iff, RealInterval.mem_mk]; dsimp only
    exact ⟨sq_nonneg _, by nlinarith [hrad.1, hrad.2, I.rad_nonneg]⟩
  · rw [linear_taylor_sq_image_eq I, Metric.hausdorffDist_self_zero, zero_add,
      RealInterval.wid_def, I.wid_eq_two_mul_rad]; dsimp; linarith

/-- Sharpness witness for the Cornelius–Lohner bound on `unitInterval`: decomposing
`0 = x^2 + (-x^2)` on `[-1, 1]` with `R = [-1, 0]` (`R.wid = 1`) achieves exact equality. -/
theorem hausdorffDist_quad_sharp_unitInterval :
    Metric.hausdorffDist ((fun _ : ℝ ↦ (0 : ℝ)) '' RealInterval.unitInterval.toSet)
      ((RealInterval.exactRange1D (fun x ↦ x ^ 2) RealInterval.unitInterval
        (continuous_pow 2).continuousOn).add ⟨-1, 0, by norm_num⟩).toSet =
      (⟨-1, 0, by norm_num⟩ : RealInterval).wid := by
  rw [exactRange1D_sq_unitInterval]
  have himg : (fun _ : ℝ ↦ (0 : ℝ)) '' RealInterval.unitInterval.toSet =
      (RealInterval.singleton 0).toSet := by
    ext y; rw [RealInterval.mem_toSet_iff, RealInterval.mem_singleton]
    refine ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, ?_, hy.symm⟩⟩
    rw [RealInterval.mem_toSet_iff, RealInterval.mem_unitInterval_iff]; norm_num
  rw [himg, ← RealInterval.hausdorffDist_eq_metric, RealInterval.hausdorffDist_def,
    RealInterval.singleton_lo, RealInterval.singleton_hi, RealInterval.add_lo, RealInterval.add_hi,
    RealInterval.wid_def]
  norm_num

/-- Concrete 2D Taylor-type range function for `(x, y) ↦ x + y ^ 2` on `B : Box2D`. -/
def bivTaylorRange2D (B : Box2D) : RealInterval :=
  (B.x.add (RealInterval.ofMidRad (B.y.mid ^ 2) (2 * |B.y.mid| * B.y.rad)
    (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg B.y.mid)) B.y.rad_nonneg))).add
    ⟨0, B.y.rad ^ 2, sq_nonneg B.y.rad⟩

@[simp] theorem bivTaylorRange2D_apply (B : Box2D) :
    bivTaylorRange2D B =
      (B.x.add (RealInterval.ofMidRad (B.y.mid ^ 2) (2 * |B.y.mid| * B.y.rad)
        (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg B.y.mid)) B.y.rad_nonneg))).add
        ⟨0, B.y.rad ^ 2, sq_nonneg B.y.rad⟩ := by rfl

/-- Non-vacuity witness: `bivTaylorRange2D` achieves convergence order `m = 2` on all subboxes of
`Box2D.unitBox` for `(x, y) ↦ x + y ^ 2`. -/
theorem hasConvergenceOrder2D_bivTaylorRange2D :
    HasConvergenceOrder2D 2 Box2D.unitBox (fun p : ℝ × ℝ ↦ p.1 + p.2 ^ 2) bivTaylorRange2D := by
  refine hasConvergenceOrder2D_of_generalizedCL
    (g := fun B p ↦ p.1 + (B.y.mid ^ 2 + 2 * B.y.mid * (p.2 - B.y.mid)))
    (r := fun B p ↦ (p.2 - B.y.mid) ^ 2)
    (G := fun B ↦ B.x.add (RealInterval.ofMidRad (B.y.mid ^ 2) (2 * |B.y.mid| * B.y.rad)
      (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg B.y.mid)) B.y.rad_nonneg)))
    (R := fun B ↦ ⟨0, B.y.rad ^ 2, sq_nonneg B.y.rad⟩)
    (C := 1 / 4) (by fun_prop) (fun B _ p _ ↦ by ring)
    (fun B _ ↦ ?_) (fun B _ ↦ ?_) (by norm_num) (fun B _ ↦ ?_)
  · rintro _ ⟨⟨x, y⟩, hp, rfl⟩
    rw [Box2D.toSet_def, Set.mem_prod] at hp
    refine RealInterval.mem_add_toSet hp.1 ?_
    rw [← linear_taylor_sq_image_eq B.y]; exact Set.mem_image_of_mem _ hp.2
  · rintro _ ⟨⟨x, y⟩, hp, rfl⟩
    rw [Box2D.toSet_def, Set.mem_prod, RealInterval.mem_toSet_iff, RealInterval.mem_toSet_iff] at hp
    have hrad := abs_le.mp (RealInterval.abs_sub_mid_le_rad hp.2)
    rw [RealInterval.mem_toSet_iff, RealInterval.mem_mk]; dsimp only
    exact ⟨sq_nonneg _, by nlinarith [hrad.1, hrad.2, B.y.rad_nonneg]⟩
  · have himg :
        (fun p : ℝ × ℝ ↦ p.1 + (B.y.mid ^ 2 + 2 * B.y.mid * (p.2 - B.y.mid))) '' B.toSet =
          (B.x.add (RealInterval.ofMidRad (B.y.mid ^ 2) (2 * |B.y.mid| * B.y.rad)
            (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg B.y.mid))
              B.y.rad_nonneg))).toSet := by
      rw [← RealInterval.toSet_add, ← linear_taylor_sq_image_eq B.y]
      ext z; refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, y⟩, hp, rfl⟩
        rw [Box2D.toSet_def, Set.mem_prod] at hp
        exact Set.add_mem_add hp.1 (Set.mem_image_of_mem _ hp.2)
      · rintro ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨(x, y), by rw [Box2D.toSet_def, Set.mem_prod]; exact ⟨hx, hy⟩, rfl⟩
    rw [himg, Metric.hausdorffDist_self_zero, zero_add, RealInterval.wid_def]
    have hrad_le : B.y.rad ≤ Max.max B.x.rad B.y.rad := le_max_right _ _
    have hwid : B.wid = 2 * Max.max B.x.rad B.y.rad := B.wid_def
    have h0 : 0 ≤ B.y.rad := B.y.rad_nonneg
    dsimp; nlinarith [sq_nonneg (Max.max B.x.rad B.y.rad - B.y.rad)]

/-- Non-vacuity witness: `bivTaylorRange2D` also achieves square-box convergence order `m = 2` on
`Box2D.unitBox` for `(x, y) ↦ x + y ^ 2`. -/
theorem hasSquareConvergenceOrder2D_bivTaylorRange2D :
    HasSquareConvergenceOrder2D 2 Box2D.unitBox
      (fun p : ℝ × ℝ ↦ p.1 + p.2 ^ 2) bivTaylorRange2D :=
  hasConvergenceOrder2D_bivTaylorRange2D.hasSquareConvergenceOrder2D

end

end NumericalAnalysis
