module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicCalderonZygmund
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Symmetric Parabolic Cylinders and Parabolic BMO Spaces

For space-time `ℝ × EuclideanSpace ℝ (Fin d)` written with the time coordinate first as `(t, x)`,
this module defines symmetric parabolic cylinders
`symParabolicCylinder r (t₀, x₀) = (t₀ - r ^ 2, t₀ + r ^ 2) × B_r(x₀)` and backward parabolic
cylinders `backwardParabolicCylinder r (t₀, x₀) = (t₀ - r ^ 2, t₀) × B_r(x₀)`, together with the
domain-localized and global symmetric parabolic BMO seminorms `parabolicBMOSeminormOn` and
`parabolicBMOSeminorm`.

We establish the topological, measure-theoretic, and scaling/translation properties of symmetric
and backward parabolic cylinders, the seminorm algebra and `L^∞` oscillation bounds, the
measure-preserving comparison bridge with closed parabolic metric balls on
`TauCeti.PDE.ParabolicPoint (Fin d)`, and cylinderwise monotone/dominated convergence stability of
mean oscillations.

## Main declarations

* `PaperLib.ParabolicBMO.symParabolicCylinder`: symmetric open parabolic cylinder
  `(t₀ - r ^ 2, t₀ + r ^ 2) × B_r(x₀)`.
* `PaperLib.ParabolicBMO.backwardParabolicCylinder`: backward open parabolic cylinder
  `(t₀ - r ^ 2, t₀) × B_r(x₀)`.
* `PaperLib.ParabolicBMO.parabolicBMOSeminormOn`, `PaperLib.ParabolicBMO.parabolicBMOSeminorm`:
  domain-localized and global symmetric parabolic BMO seminorms in `ℝ≥0∞`.
* `PaperLib.ParabolicBMO.parabolicBMOSeminormOn_add_le`,
  `PaperLib.ParabolicBMO.parabolicBMOSeminormOn_le_two_mul_of_abs_le`: subadditivity and `L^∞`
  bound `‖f‖_{pBMO(Ω)} ≤ 2 B`.
* `PaperLib.ParabolicBMO.toParabolicPoint`,
  `PaperLib.ParabolicBMO.setLAverage_symParabolicCylinder_le_of_closedBall_parabolicPoint`:
  measure-preserving bridge from closed parabolic balls on `ParabolicPoint (Fin d)` to symmetric
  parabolic cylinders.
* `PaperLib.ParabolicBMO.setLAverage_symParabolicCylinder_le_of_tendsto_of_nonneg_le`,
  `PaperLib.ParabolicBMO.setLAverage_symParabolicCylinder_le_of_monotone_tendsto`: stability of
  cylinder mean-oscillation bounds under dominated nonnegative and monotone pointwise limits.
-/

public section

noncomputable section

namespace PaperLib.ParabolicBMO

open Filter MeasureTheory Metric Set TauCeti TauCeti.PDE WithLp
open scoped ENNReal NNReal Topology

/-! ### Symmetric and backward parabolic cylinders -/

section Cylinders

/-- Symmetric open parabolic cylinder `(z₀.1 - r ^ 2, z₀.1 + r ^ 2) × B_r(z₀.2)` in
`ℝ × EuclideanSpace ℝ (Fin d)`. -/
def symParabolicCylinder {d : ℕ} (r : ℝ) (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Set.Ioo (z₀.1 - r ^ 2) (z₀.1 + r ^ 2) ×ˢ Metric.ball z₀.2 r

/-- Backward open parabolic cylinder `(z₀.1 - r ^ 2, z₀.1) × B_r(z₀.2)` in
`ℝ × EuclideanSpace ℝ (Fin d)`. -/
def backwardParabolicCylinder {d : ℕ} (r : ℝ) (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Set.Ioo (z₀.1 - r ^ 2) z₀.1 ×ˢ Metric.ball z₀.2 r

theorem symParabolicCylinder_def {d : ℕ} (r : ℝ) (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    symParabolicCylinder r z₀ =
      Set.Ioo (z₀.1 - r ^ 2) (z₀.1 + r ^ 2) ×ˢ Metric.ball z₀.2 r := by
  rfl

theorem backwardParabolicCylinder_def {d : ℕ} (r : ℝ) (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    backwardParabolicCylinder r z₀ =
      Set.Ioo (z₀.1 - r ^ 2) z₀.1 ×ˢ Metric.ball z₀.2 r := by
  rfl

@[simp, grind =]
theorem mem_symParabolicCylinder {d : ℕ} {r : ℝ} {z z₀ : ℝ × EuclideanSpace ℝ (Fin d)} :
    z ∈ symParabolicCylinder r z₀ ↔
      z₀.1 - r ^ 2 < z.1 ∧ z.1 < z₀.1 + r ^ 2 ∧ dist z.2 z₀.2 < r := by
  simp [symParabolicCylinder, Set.mem_prod, Set.mem_Ioo, Metric.mem_ball, and_assoc]

@[simp, grind =]
theorem mem_backwardParabolicCylinder {d : ℕ} {r : ℝ} {z z₀ : ℝ × EuclideanSpace ℝ (Fin d)} :
    z ∈ backwardParabolicCylinder r z₀ ↔
      z₀.1 - r ^ 2 < z.1 ∧ z.1 < z₀.1 ∧ dist z.2 z₀.2 < r := by
  simp [backwardParabolicCylinder, Set.mem_prod, Set.mem_Ioo, Metric.mem_ball, and_assoc]

theorem symParabolicCylinder_of_nonpos {d : ℕ} {r : ℝ} (hr : r ≤ 0)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    symParabolicCylinder r z₀ = ∅ := by
  simp [symParabolicCylinder, Metric.ball_eq_empty.2 hr]

theorem backwardParabolicCylinder_of_nonpos {d : ℕ} {r : ℝ} (hr : r ≤ 0)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    backwardParabolicCylinder r z₀ = ∅ := by
  simp [backwardParabolicCylinder, Metric.ball_eq_empty.2 hr]

/-- Every symmetric parabolic cylinder is open in `ℝ × EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_symParabolicCylinder {d : ℕ} (r : ℝ) (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    IsOpen (symParabolicCylinder r z₀) :=
  isOpen_Ioo.prod Metric.isOpen_ball

/-- Every backward parabolic cylinder is open in `ℝ × EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_backwardParabolicCylinder {d : ℕ} (r : ℝ) (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    IsOpen (backwardParabolicCylinder r z₀) :=
  isOpen_Ioo.prod Metric.isOpen_ball

/-- Every symmetric parabolic cylinder is Borel measurable. -/
theorem measurableSet_symParabolicCylinder {d : ℕ} (r : ℝ) (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (symParabolicCylinder r z₀) :=
  (isOpen_symParabolicCylinder r z₀).measurableSet

/-- Every backward parabolic cylinder is Borel measurable. -/
theorem measurableSet_backwardParabolicCylinder {d : ℕ} (r : ℝ)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (backwardParabolicCylinder r z₀) :=
  (isOpen_backwardParabolicCylinder r z₀).measurableSet

theorem center_mem_symParabolicCylinder {d : ℕ} {r : ℝ} (hr : 0 < r)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    z₀ ∈ symParabolicCylinder r z₀ := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  simp [hr, hr2]

/-- A symmetric parabolic cylinder of positive radius is nonempty. -/
theorem symParabolicCylinder_nonempty {d : ℕ} {r : ℝ} (hr : 0 < r)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    (symParabolicCylinder r z₀).Nonempty :=
  ⟨z₀, center_mem_symParabolicCylinder hr z₀⟩

/-- A backward parabolic cylinder of positive radius is nonempty. -/
theorem backwardParabolicCylinder_nonempty {d : ℕ} {r : ℝ} (hr : 0 < r)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    (backwardParabolicCylinder r z₀).Nonempty := by
  refine ⟨(z₀.1 - r ^ 2 / 2, z₀.2), ?_⟩
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  rw [mem_backwardParabolicCylinder]
  exact ⟨by linarith, by linarith, by simpa using hr⟩

/-- Every backward parabolic cylinder is contained in the concentric symmetric parabolic cylinder
of the same radius. -/
theorem backwardParabolicCylinder_subset_symParabolicCylinder {d : ℕ} (r : ℝ)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    backwardParabolicCylinder r z₀ ⊆ symParabolicCylinder r z₀ := by
  intro z hz
  rw [mem_backwardParabolicCylinder] at hz
  rw [mem_symParabolicCylinder]
  exact ⟨hz.1, hz.2.1.trans_le (le_add_of_nonneg_right (sq_nonneg r)), hz.2.2⟩

/-- When `0 ≤ z₀.1 - r ^ 2`, the symmetric parabolic cylinder `symParabolicCylinder r z₀` lies
inside the open forward half-space `(0, ∞) × ℝ^d`. -/
theorem symParabolicCylinder_subset_Ioi_prod_univ {d : ℕ} {r : ℝ}
    {z₀ : ℝ × EuclideanSpace ℝ (Fin d)} (hz₀ : 0 ≤ z₀.1 - r ^ 2) :
    symParabolicCylinder r z₀ ⊆ Set.Ioi 0 ×ˢ Set.univ := by
  intro z hz
  rw [mem_symParabolicCylinder] at hz
  exact ⟨hz₀.trans_lt hz.1, Set.mem_univ _⟩

/-- When `0 ≤ z₀.1 - r ^ 2`, the backward parabolic cylinder `backwardParabolicCylinder r z₀` lies
inside the open forward half-space `(0, ∞) × ℝ^d`. -/
theorem backwardParabolicCylinder_subset_Ioi_prod_univ {d : ℕ} {r : ℝ}
    {z₀ : ℝ × EuclideanSpace ℝ (Fin d)} (hz₀ : 0 ≤ z₀.1 - r ^ 2) :
    backwardParabolicCylinder r z₀ ⊆ Set.Ioi 0 ×ˢ Set.univ :=
  (backwardParabolicCylinder_subset_symParabolicCylinder r z₀).trans
    (symParabolicCylinder_subset_Ioi_prod_univ hz₀)

/-- Product-volume formula for a symmetric parabolic cylinder. -/
theorem volume_symParabolicCylinder_eq {d : ℕ} (r : ℝ) (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    volume (symParabolicCylinder r z₀) =
      ENNReal.ofReal (2 * r ^ 2) * volume (Metric.ball z₀.2 r) := by
  rw [symParabolicCylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  congr 2
  ring

/-- Product-volume formula for a backward parabolic cylinder. -/
theorem volume_backwardParabolicCylinder_eq {d : ℕ} (r : ℝ) (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    volume (backwardParabolicCylinder r z₀) =
      ENNReal.ofReal (r ^ 2) * volume (Metric.ball z₀.2 r) := by
  rw [backwardParabolicCylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  congr 2
  ring

/-- A symmetric parabolic cylinder of positive radius has strictly positive Lebesgue volume. -/
theorem volume_symParabolicCylinder_pos {d : ℕ} {r : ℝ} (hr : 0 < r)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    0 < volume (symParabolicCylinder r z₀) :=
  (isOpen_symParabolicCylinder r z₀).measure_pos volume (symParabolicCylinder_nonempty hr z₀)

/-- A backward parabolic cylinder of positive radius has strictly positive Lebesgue volume. -/
theorem volume_backwardParabolicCylinder_pos {d : ℕ} {r : ℝ} (hr : 0 < r)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    0 < volume (backwardParabolicCylinder r z₀) :=
  (isOpen_backwardParabolicCylinder r z₀).measure_pos volume
    (backwardParabolicCylinder_nonempty hr z₀)

/-- Every symmetric parabolic cylinder has finite Lebesgue volume. -/
theorem volume_symParabolicCylinder_ne_top {d : ℕ} (r : ℝ) (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    volume (symParabolicCylinder r z₀) ≠ ⊤ := by
  rw [volume_symParabolicCylinder_eq]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

/-- Every backward parabolic cylinder has finite Lebesgue volume. -/
theorem volume_backwardParabolicCylinder_ne_top {d : ℕ} (r : ℝ)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    volume (backwardParabolicCylinder r z₀) ≠ ⊤ := by
  rw [volume_backwardParabolicCylinder_eq]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

/-- The Lebesgue volume of a symmetric parabolic cylinder is twice that of the backward parabolic
cylinder of the same center and radius. -/
theorem volume_symParabolicCylinder_eq_two_mul {d : ℕ} (r : ℝ)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    volume (symParabolicCylinder r z₀) = 2 * volume (backwardParabolicCylinder r z₀) := by
  rw [volume_symParabolicCylinder_eq, volume_backwardParabolicCylinder_eq,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]

@[simp]
theorem preimage_add_right_symParabolicCylinder {d : ℕ} (r : ℝ)
    (z₀ b : ℝ × EuclideanSpace ℝ (Fin d)) :
    (fun z ↦ z + b) ⁻¹' symParabolicCylinder r z₀ = symParabolicCylinder r (z₀ - b) := by
  ext z
  simp only [Set.mem_preimage, mem_symParabolicCylinder, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, dist_eq_norm]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, ?_⟩⟩
  · convert h3 using 2; abel
  · convert h3 using 2; abel

@[simp]
theorem preimage_add_right_backwardParabolicCylinder {d : ℕ} (r : ℝ)
    (z₀ b : ℝ × EuclideanSpace ℝ (Fin d)) :
    (fun z ↦ z + b) ⁻¹' backwardParabolicCylinder r z₀ = backwardParabolicCylinder r (z₀ - b) := by
  ext z
  simp only [Set.mem_preimage, mem_backwardParabolicCylinder, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, dist_eq_norm]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, ?_⟩⟩
  · convert h3 using 2; abel
  · convert h3 using 2; abel

end Cylinders

/-! ### Symmetric parabolic BMO seminorms -/

section Seminorm

/-- Domain-localized symmetric parabolic BMO seminorm on `Ω ⊆ ℝ × EuclideanSpace ℝ (Fin d)`,
defined as the supremum in `ℝ≥0∞` of mean oscillations over all symmetric parabolic cylinders
`symParabolicCylinder r z₀ ⊆ Ω` with `0 < r`. -/
noncomputable def parabolicBMOSeminormOn {d : ℕ}
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨆ (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) (_ : 0 < r)
    (_ : symParabolicCylinder r z₀ ⊆ Ω),
    ⨍⁻ z in symParabolicCylinder r z₀,
      ‖f z - ⨍ w in symParabolicCylinder r z₀, f w‖ₑ

/-- Global symmetric parabolic BMO seminorm on `ℝ × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def parabolicBMOSeminorm {d : ℕ}
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  parabolicBMOSeminormOn f Set.univ

theorem parabolicBMOSeminormOn_def {d : ℕ}
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) :
    parabolicBMOSeminormOn f Ω =
      ⨆ (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) (_ : 0 < r)
        (_ : symParabolicCylinder r z₀ ⊆ Ω),
        ⨍⁻ z in symParabolicCylinder r z₀,
          ‖f z - ⨍ w in symParabolicCylinder r z₀, f w‖ₑ := by
  rfl

theorem parabolicBMOSeminorm_def {d : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    parabolicBMOSeminorm f = parabolicBMOSeminormOn f Set.univ := by
  rfl

theorem parabolicBMOSeminormOn_le_iff {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {a : ℝ≥0∞} :
    parabolicBMOSeminormOn f Ω ≤ a ↔
      ∀ (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ),
        0 < r → symParabolicCylinder r z₀ ⊆ Ω →
          ⨍⁻ z in symParabolicCylinder r z₀,
            ‖f z - ⨍ w in symParabolicCylinder r z₀, f w‖ₑ ≤ a := by
  simp only [parabolicBMOSeminormOn, iSup_le_iff]

theorem parabolicBMOSeminorm_le_iff {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {a : ℝ≥0∞} :
    parabolicBMOSeminorm f ≤ a ↔
      ∀ (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ),
        0 < r →
          ⨍⁻ z in symParabolicCylinder r z₀,
            ‖f z - ⨍ w in symParabolicCylinder r z₀, f w‖ₑ ≤ a := by
  simp only [parabolicBMOSeminorm, parabolicBMOSeminormOn_le_iff, Set.subset_univ,
    forall_true_left]

/-- On any symmetric parabolic cylinder of positive radius contained in `Ω`, the mean oscillation
of `f` is bounded by `parabolicBMOSeminormOn f Ω`. -/
theorem setLAverage_symParabolicCylinder_le_parabolicBMOSeminormOn {d : ℕ}
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {z₀ : ℝ × EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hQ : symParabolicCylinder r z₀ ⊆ Ω) :
    ⨍⁻ z in symParabolicCylinder r z₀,
      ‖f z - ⨍ w in symParabolicCylinder r z₀, f w‖ₑ ≤
      parabolicBMOSeminormOn f Ω :=
  parabolicBMOSeminormOn_le_iff.1 le_rfl z₀ r hr hQ

/-- On any symmetric parabolic cylinder of positive radius, the mean oscillation of `f` is bounded
by `parabolicBMOSeminorm f`. -/
theorem setLAverage_symParabolicCylinder_le_parabolicBMOSeminorm {d : ℕ}
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ⨍⁻ z in symParabolicCylinder r z₀,
      ‖f z - ⨍ w in symParabolicCylinder r z₀, f w‖ₑ ≤
      parabolicBMOSeminorm f :=
  setLAverage_symParabolicCylinder_le_parabolicBMOSeminormOn f hr (Set.subset_univ _)

@[simp]
theorem parabolicBMOSeminormOn_const {d : ℕ} (c : ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) :
    parabolicBMOSeminormOn (fun _ ↦ c) Ω = 0 := by
  refine nonpos_iff_eq_zero.1 (parabolicBMOSeminormOn_le_iff.2 fun z₀ r hr _ ↦ ?_)
  rw [setAverage_const (volume_symParabolicCylinder_pos hr z₀).ne'
    (volume_symParabolicCylinder_ne_top r z₀)]
  simp

@[simp]
theorem parabolicBMOSeminorm_const {d : ℕ} (c : ℝ) :
    parabolicBMOSeminorm (d := d) (fun _ ↦ c) = 0 :=
  parabolicBMOSeminormOn_const c Set.univ

@[simp]
theorem parabolicBMOSeminormOn_zero {d : ℕ} (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) :
    parabolicBMOSeminormOn (0 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) Ω = 0 :=
  parabolicBMOSeminormOn_const 0 Ω

@[simp]
theorem parabolicBMOSeminorm_zero {d : ℕ} :
    parabolicBMOSeminorm (0 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) = 0 :=
  parabolicBMOSeminorm_const 0

/-- Domain monotonicity of `parabolicBMOSeminormOn`. -/
theorem parabolicBMOSeminormOn_mono {d : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    {Ω₁ Ω₂ : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : Ω₁ ⊆ Ω₂) :
    parabolicBMOSeminormOn f Ω₁ ≤ parabolicBMOSeminormOn f Ω₂ :=
  parabolicBMOSeminormOn_le_iff.2 fun _ _ hr hQ ↦
    setLAverage_symParabolicCylinder_le_parabolicBMOSeminormOn f hr (hQ.trans hΩ)

/-- Every domain-localized parabolic BMO seminorm is bounded by the global seminorm. -/
theorem parabolicBMOSeminormOn_le_parabolicBMOSeminorm {d : ℕ}
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) :
    parabolicBMOSeminormOn f Ω ≤ parabolicBMOSeminorm f :=
  parabolicBMOSeminormOn_mono f (Set.subset_univ Ω)

/-- `parabolicBMOSeminormOn` depends only on the almost-everywhere equivalence class on `Ω`. -/
theorem parabolicBMOSeminormOn_congr_ae {d : ℕ}
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hfg : f =ᵐ[volume.restrict Ω] g) :
    parabolicBMOSeminormOn f Ω = parabolicBMOSeminormOn g Ω := by
  have hle : ∀ {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
      u =ᵐ[volume.restrict Ω] v → parabolicBMOSeminormOn u Ω ≤ parabolicBMOSeminormOn v Ω := by
    intro u v huv
    refine parabolicBMOSeminormOn_le_iff.2 fun z₀ r hr hQ ↦ ?_
    have hQae : u =ᵐ[volume.restrict (symParabolicCylinder r z₀)] v :=
      ae_restrict_of_ae_restrict_of_subset hQ huv
    have havg : ⨍ w in symParabolicCylinder r z₀, u w =
        ⨍ w in symParabolicCylinder r z₀, v w := average_congr hQae
    have hsub : (fun z ↦ ‖u z - ⨍ w in symParabolicCylinder r z₀, u w‖ₑ) =ᵐ[
        volume.restrict (symParabolicCylinder r z₀)]
        fun z ↦ ‖v z - ⨍ w in symParabolicCylinder r z₀, v w‖ₑ :=
      hQae.mono fun z hz ↦ by dsimp only; rw [hz, havg]
    rw [laverage_congr hsub]
    exact setLAverage_symParabolicCylinder_le_parabolicBMOSeminormOn v hr hQ
  exact le_antisymm (hle hfg) (hle hfg.symm)

/-- Scalar homogeneity of `parabolicBMOSeminormOn`. -/
theorem parabolicBMOSeminormOn_const_mul {d : ℕ} (c : ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) :
    parabolicBMOSeminormOn (fun z ↦ c * f z) Ω = ‖c‖ₑ * parabolicBMOSeminormOn f Ω := by
  simp only [parabolicBMOSeminormOn, ENNReal.mul_iSup]
  congr with z₀; congr with r; congr with hr; congr with hQ
  simpa only [smul_eq_mul] using
    TauCeti.setLAverage_enorm_const_smul_sub_setAverage (μ := volume) (f := f) c
      (symParabolicCylinder r z₀)

/-- Scalar homogeneity of `parabolicBMOSeminorm`. -/
theorem parabolicBMOSeminorm_const_mul {d : ℕ} (c : ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    parabolicBMOSeminorm (fun z ↦ c * f z) = ‖c‖ₑ * parabolicBMOSeminorm f :=
  parabolicBMOSeminormOn_const_mul c f Set.univ

@[simp]
theorem parabolicBMOSeminormOn_neg {d : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) :
    parabolicBMOSeminormOn (-f) Ω = parabolicBMOSeminormOn f Ω := by
  simpa [Pi.neg_def] using parabolicBMOSeminormOn_const_mul (-1 : ℝ) f Ω

@[simp]
theorem parabolicBMOSeminorm_neg {d : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    parabolicBMOSeminorm (-f) = parabolicBMOSeminorm f :=
  parabolicBMOSeminormOn_neg f Set.univ

/-- Adding a constant leaves `parabolicBMOSeminormOn` unchanged on a.e. strongly measurable
functions. -/
theorem parabolicBMOSeminormOn_add_const {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) (c : ℝ) :
    parabolicBMOSeminormOn (fun z ↦ f z + c) Ω = parabolicBMOSeminormOn f Ω := by
  refine le_antisymm
    (parabolicBMOSeminormOn_le_iff.2 fun z₀ r hr hQ ↦ ?_)
    (parabolicBMOSeminormOn_le_iff.2 fun z₀ r hr hQ ↦ ?_)
  · rw [TauCeti.setLAverage_enorm_add_const_sub (hf.mono_set hQ) c]
    exact setLAverage_symParabolicCylinder_le_parabolicBMOSeminormOn f hr hQ
  · rw [← TauCeti.setLAverage_enorm_add_const_sub (hf.mono_set hQ) c]
    exact setLAverage_symParabolicCylinder_le_parabolicBMOSeminormOn (fun z ↦ f z + c) hr hQ

/-- Triangle inequality for `parabolicBMOSeminormOn` for functions integrable on symmetric
parabolic cylinders contained in `Ω`. -/
theorem parabolicBMOSeminormOn_add_le {d : ℕ}
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hf : ∀ z₀ r, 0 < r → symParabolicCylinder r z₀ ⊆ Ω →
      IntegrableOn f (symParabolicCylinder r z₀) volume)
    (hg : ∀ z₀ r, 0 < r → symParabolicCylinder r z₀ ⊆ Ω →
      IntegrableOn g (symParabolicCylinder r z₀) volume) :
    parabolicBMOSeminormOn (f + g) Ω ≤
      parabolicBMOSeminormOn f Ω + parabolicBMOSeminormOn g Ω := by
  refine parabolicBMOSeminormOn_le_iff.2 fun z₀ r hr hQ ↦ ?_
  have hfi := hf z₀ r hr hQ
  have hgi := hg z₀ r hr hQ
  refine (TauCeti.setLAverage_enorm_add_sub_le hfi.aestronglyMeasurable
    hgi.aestronglyMeasurable).trans ?_
  exact add_le_add
    (setLAverage_symParabolicCylinder_le_parabolicBMOSeminormOn f hr hQ)
    (setLAverage_symParabolicCylinder_le_parabolicBMOSeminormOn g hr hQ)

/-- Global triangle inequality for `parabolicBMOSeminorm` on a.e. strongly measurable functions. -/
theorem parabolicBMOSeminorm_add_le {d : ℕ}
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    parabolicBMOSeminorm (f + g) ≤ parabolicBMOSeminorm f + parabolicBMOSeminorm g := by
  refine parabolicBMOSeminorm_le_iff.2 fun z₀ r hr ↦ ?_
  refine (TauCeti.setLAverage_enorm_add_sub_le hf.restrict hg.restrict).trans ?_
  exact add_le_add
    (setLAverage_symParabolicCylinder_le_parabolicBMOSeminorm f z₀ hr)
    (setLAverage_symParabolicCylinder_le_parabolicBMOSeminorm g z₀ hr)

/-- On any symmetric parabolic cylinder on which `f` is integrable, the mean oscillation about
the cylinder average is at most twice the mean oscillation about any constant `c : ℝ`. -/
theorem setLAverage_symParabolicCylinder_le_two_mul_const {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {r : ℝ} {z₀ : ℝ × EuclideanSpace ℝ (Fin d)}
    (hf : IntegrableOn f (symParabolicCylinder r z₀) volume) (c : ℝ) :
    ⨍⁻ z in symParabolicCylinder r z₀,
      ‖f z - ⨍ w in symParabolicCylinder r z₀, f w‖ₑ ≤
      2 * ⨍⁻ z in symParabolicCylinder r z₀, ‖f z - c‖ₑ :=
  TauCeti.setLAverage_enorm_sub_setAverage_le hf c

/-- Bounding the oscillation on each symmetric cylinder in `Ω` about some cylinder-dependent
constant `c` by `A` bounds `parabolicBMOSeminormOn f Ω` by `2 * A`. -/
theorem parabolicBMOSeminormOn_le_two_mul_of_exists_const {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {A : ℝ≥0∞}
    (hf : ∀ z₀ r, 0 < r → symParabolicCylinder r z₀ ⊆ Ω →
      IntegrableOn f (symParabolicCylinder r z₀) volume)
    (hc : ∀ z₀ r, 0 < r → symParabolicCylinder r z₀ ⊆ Ω →
      ∃ c : ℝ, ⨍⁻ z in symParabolicCylinder r z₀, ‖f z - c‖ₑ ≤ A) :
    parabolicBMOSeminormOn f Ω ≤ 2 * A := by
  refine parabolicBMOSeminormOn_le_iff.2 fun z₀ r hr hQ ↦ ?_
  obtain ⟨c, hcQ⟩ := hc z₀ r hr hQ
  exact (setLAverage_symParabolicCylinder_le_two_mul_const (hf z₀ r hr hQ) c).trans (by gcongr)

/-- Pointwise boundedness implies bounded symmetric parabolic mean oscillation: if `|f z| ≤ B`
on `Ω` (with `0 ≤ B`) and `f` is a.e. strongly measurable on `Ω`, then
`parabolicBMOSeminormOn f Ω ≤ ENNReal.ofReal (2 * B)`. -/
theorem parabolicBMOSeminormOn_le_two_mul_of_abs_le {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hf : AEStronglyMeasurable f (volume.restrict Ω))
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ z ∈ Ω, |f z| ≤ B) :
    parabolicBMOSeminormOn f Ω ≤ ENNReal.ofReal (2 * B) := by
  rw [ENNReal.ofReal_mul' hB, ENNReal.ofReal_ofNat]
  refine parabolicBMOSeminormOn_le_two_mul_of_exists_const (fun z₀ r _ hQ ↦ ?_)
    (fun z₀ r _ hQ ↦ ⟨0, ?_⟩)
  · have : IsFiniteMeasure (volume.restrict (symParabolicCylinder r z₀)) :=
      isFiniteMeasure_restrict.2 (volume_symParabolicCylinder_ne_top r z₀)
    refine Integrable.of_bound (hf.mono_set hQ) B ?_
    filter_upwards [ae_restrict_mem (measurableSet_symParabolicCylinder r z₀)] with z hz
    rw [Real.norm_eq_abs]
    exact hfB z (hQ hz)
  · refine (laverage_le_essSup _).trans (essSup_le_of_ae_le _ ?_)
    filter_upwards [ae_restrict_mem (measurableSet_symParabolicCylinder r z₀)] with z hz
    rw [sub_zero, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hfB z (hQ hz))

/-- Global boundedness estimate `parabolicBMOSeminorm f ≤ ENNReal.ofReal (2 * B)` for a.e. strongly
measurable functions satisfying `|f z| ≤ B` everywhere (`0 ≤ B`). -/
theorem parabolicBMOSeminorm_le_two_mul_of_abs_le {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f volume)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ z, |f z| ≤ B) :
    parabolicBMOSeminorm f ≤ ENNReal.ofReal (2 * B) :=
  parabolicBMOSeminormOn_le_two_mul_of_abs_le (by simpa using hf) hB (fun z _ ↦ hfB z)

/-- `L^∞` bound `parabolicBMOSeminormOn f Ω ≤ 2 * eLpNorm f ∞ (volume.restrict Ω)`. -/
theorem parabolicBMOSeminormOn_le_two_mul_eLpNorm_top {d : ℕ}
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) :
    parabolicBMOSeminormOn f Ω ≤ 2 * eLpNorm f ⊤ (volume.restrict Ω) := by
  refine parabolicBMOSeminormOn_le_iff.2 fun z₀ r _ hQ ↦ ?_
  have hae : ∀ᵐ z ∂volume.restrict (symParabolicCylinder r z₀),
      ‖f z‖ₑ ≤ eLpNorm f ⊤ (volume.restrict Ω) :=
    ae_restrict_of_ae_restrict_of_subset hQ
      (ae_le_eLpNormEssSup.mono fun _ hz ↦ hz.trans eLpNormEssSup_le_eLpNorm_top)
  have havg : ‖⨍ w in symParabolicCylinder r z₀, f w‖ₑ ≤ eLpNorm f ⊤ (volume.restrict Ω) :=
    (TauCeti.enorm_setAverage_le_setLAverage _ _ _).trans
      ((laverage_le_essSup _).trans (essSup_le_of_ae_le _ hae))
  refine (laverage_le_essSup _).trans (essSup_le_of_ae_le _ (hae.mono fun z hz ↦ ?_))
  rw [two_mul]
  exact eNorm_sub_le.trans (add_le_add hz havg)

/-- Space-time translation invariance of `parabolicBMOSeminorm`. -/
@[simp]
theorem parabolicBMOSeminorm_comp_add_right {d : ℕ}
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (b : ℝ × EuclideanSpace ℝ (Fin d)) :
    parabolicBMOSeminorm (fun z ↦ f (z + b)) = parabolicBMOSeminorm f := by
  let e : (ℝ × EuclideanSpace ℝ (Fin d)) ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (MeasurableEquiv.addRight b.1).prodCongr (MeasurableEquiv.addRight b.2)
  have he_coe : (e : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d)) =
      fun z ↦ z + b := by
    ext z <;> rfl
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    have h1 : MeasurePreserving (MeasurableEquiv.addRight b.1) volume volume :=
      ⟨(MeasurableEquiv.addRight b.1).measurable, map_add_right_eq_self volume b.1⟩
    have h2 : MeasurePreserving (MeasurableEquiv.addRight b.2) volume volume :=
      ⟨(MeasurableEquiv.addRight b.2).measurable, map_add_right_eq_self volume b.2⟩
    exact h1.prod h2
  have hmap : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).map e = (1 : ℝ≥0∞) • volume := by
    rw [hmp.map_eq, one_smul]
  have hosc (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) :
      ⨍⁻ z in symParabolicCylinder r z₀,
        ‖f (z + b) - ⨍ w in symParabolicCylinder r z₀, f (w + b)‖ₑ =
      ⨍⁻ z in symParabolicCylinder r (z₀ + b),
        ‖f z - ⨍ w in symParabolicCylinder r (z₀ + b), f w‖ₑ := by
    have hpre : e ⁻¹' symParabolicCylinder r (z₀ + b) = symParabolicCylinder r z₀ := by
      rw [← Set.preimage_id' (s := e ⁻¹' _), Set.preimage_id', he_coe,
        preimage_add_right_symParabolicCylinder, add_sub_cancel_right]
    simpa [he_coe, hpre] using
      TauCeti.setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul
        hmap one_ne_zero ENNReal.one_ne_top f (symParabolicCylinder r (z₀ + b))
  refine le_antisymm
    (parabolicBMOSeminorm_le_iff.2 fun z₀ r hr ↦ ?_)
    (parabolicBMOSeminorm_le_iff.2 fun z₀ r hr ↦ ?_)
  · rw [hosc]
    exact setLAverage_symParabolicCylinder_le_parabolicBMOSeminorm f (z₀ + b) hr
  · have h := setLAverage_symParabolicCylinder_le_parabolicBMOSeminorm (fun z ↦ f (z + b))
      (z₀ - b) hr
    rwa [hosc, sub_add_cancel] at h

end Seminorm

/-! ### Bridge with `TauCeti.PDE.ParabolicPoint` -/

section ParabolicPointBridge

/-- Coordinate swap from time-first Euclidean space-time `ℝ × EuclideanSpace ℝ (Fin d)` to
space-first parabolic metric space-time `ParabolicPoint (Fin d)`. -/
def toParabolicPoint {d : ℕ} (z : ℝ × EuclideanSpace ℝ (Fin d)) : ParabolicPoint (Fin d) :=
  ⟨(EuclideanSpace.equiv (Fin d) ℝ) z.2, z.1⟩

theorem toParabolicPoint_def {d : ℕ} (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    toParabolicPoint z = ⟨(EuclideanSpace.equiv (Fin d) ℝ) z.2, z.1⟩ := by
  rfl

@[simp, grind =]
theorem toParabolicPoint_space {d : ℕ} (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    (toParabolicPoint z).space = (EuclideanSpace.equiv (Fin d) ℝ) z.2 := by
  rfl

@[simp, grind =]
theorem toParabolicPoint_time {d : ℕ} (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    (toParabolicPoint z).time = z.1 := by
  rfl

/-- Measurable equivalence between `ℝ × EuclideanSpace ℝ (Fin d)` and `ParabolicPoint (Fin d)`
whose underlying map is `toParabolicPoint`. -/
def toParabolicPointMeasurableEquiv (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d)) ≃ᵐ ParabolicPoint (Fin d) :=
  ((MeasurableEquiv.prodComm).trans
    ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ))).trans
    (ParabolicPoint.toProdMeasurableEquiv (Fin d)).symm

@[simp]
theorem coe_toParabolicPointMeasurableEquiv (d : ℕ) :
    (toParabolicPointMeasurableEquiv d :
      ℝ × EuclideanSpace ℝ (Fin d) → ParabolicPoint (Fin d)) =
      toParabolicPoint (d := d) := by
  ext z : 1
  rfl

/-- `toParabolicPoint` is measure-preserving between Lebesgue product measure on
`ℝ × EuclideanSpace ℝ (Fin d)` and `volume` on `ParabolicPoint (Fin d)`. -/
theorem measurePreserving_toParabolicPoint (d : ℕ) :
    MeasurePreserving (toParabolicPoint (d := d)) volume volume := by
  rw [← coe_toParabolicPointMeasurableEquiv d]
  have h1 : MeasurePreserving (MeasurableEquiv.prodComm :
      (ℝ × EuclideanSpace ℝ (Fin d)) ≃ᵐ (EuclideanSpace ℝ (Fin d) × ℝ)) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have h2 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    have hofLp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume := by
      simpa [MeasurableEquiv.coe_toLp_symm] using PiLp.volume_preserving_ofLp (Fin d)
    exact hofLp.prod (MeasurePreserving.id volume)
  exact (ParabolicPoint.measurePreserving_symm_toProd (ι := Fin d)).comp (h2.comp h1)

/-- For `0 < r`, `toParabolicPoint` maps `symParabolicCylinder r z₀` into the closed parabolic
metric ball `Metric.closedBall (toParabolicPoint z₀) r`. -/
theorem image_toParabolicPoint_symParabolicCylinder_subset_closedBall {d : ℕ} {r : ℝ}
    (hr : 0 < r) (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    toParabolicPoint '' symParabolicCylinder r z₀ ⊆
      Metric.closedBall (toParabolicPoint z₀) r := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_symParabolicCylinder] at hz
  rw [ParabolicPoint.mem_closedBall_iff hr.le]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
    intro i
    have hcoord : ‖z.2.ofLp i - z₀.2.ofLp i‖ ≤ ‖z.2 - z₀.2‖ :=
      PiLp.norm_apply_le (z.2 - z₀.2) i
    simpa [toParabolicPoint_space, Real.dist_eq] using
      hcoord.trans (dist_eq_norm z.2 z₀.2 ▸ hz.2.2.le)
  · rw [Set.mem_Icc, toParabolicPoint_time, toParabolicPoint_time]
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    exact ⟨by linarith [hz.1], by linarith [hz.2.1]⟩

/-- Dimensional upper bound on the volume ratio between `closedBall (toParabolicPoint z₀) r` and
`symParabolicCylinder r z₀`. -/
theorem volume_closedBall_toParabolicPoint_le {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 < r)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    volume (Metric.closedBall (toParabolicPoint z₀) r) ≤
      ENNReal.ofReal (2 * Real.sqrt d ^ d) * volume (symParabolicCylinder r z₀) := by
  have hcube := EuclideanSpace.measure_preimage_ofLp_closedBall_le
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) z₀.2 r
  have hvol_cube : (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (ofLp ⁻¹' Metric.closedBall (ofLp z₀.2) r) = ENNReal.ofReal ((2 * r) ^ d) := by
    rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet, Real.volume_pi_closedBall _ hr.le,
      Fintype.card_fin]
  rw [hvol_cube, Fintype.card_fin] at hcube
  rw [ParabolicPoint.volume_closedBall _ hr.le, Fintype.card_fin,
    volume_symParabolicCylinder_eq, ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal ((2 * r) ^ d) * ENNReal.ofReal (4 * r ^ 2)
      ≤ (ENNReal.ofReal (Real.sqrt d ^ d) * volume (Metric.ball z₀.2 r)) *
          (2 * ENNReal.ofReal (2 * r ^ 2)) := by
        gcongr
        rw [show 4 * r ^ 2 = 2 * (2 * r ^ 2) by ring, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat]
    _ = ENNReal.ofReal (2 * Real.sqrt d ^ d) *
          (ENNReal.ofReal (2 * r ^ 2) * volume (Metric.ball z₀.2 r)) := by
        rw [ENNReal.ofReal_mul zero_le_two (q := Real.sqrt d ^ d), ENNReal.ofReal_ofNat]
        ring

/-- Dimensional constant `4 * d ^ (d / 2)` governing the mean-oscillation bridge from closed
parabolic metric balls on `ParabolicPoint (Fin d)` to symmetric parabolic cylinders. -/
def parabolicPointBridgeConst (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * Real.sqrt d ^ d)

theorem parabolicPointBridgeConst_def (d : ℕ) :
    parabolicPointBridgeConst d = ENNReal.ofReal (4 * Real.sqrt d ^ d) := by
  rfl

theorem parabolicPointBridgeConst_pos (d : ℕ) : 0 < parabolicPointBridgeConst d := by
  rw [parabolicPointBridgeConst, ENNReal.ofReal_pos]
  rcases eq_or_ne d 0 with rfl | hd
  · norm_num
  · have hd' : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
    positivity

theorem parabolicPointBridgeConst_ne_top (d : ℕ) : parabolicPointBridgeConst d ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- **Parabolic metric ball to symmetric cylinder bridge**: if `g : ParabolicPoint (Fin d) → ℝ` is
integrable on `closedBall (toParabolicPoint z₀) r` (`0 < r`, `d ≥ 1`) with mean oscillation at
most `M`, then `g ∘ toParabolicPoint` has mean oscillation at most
`parabolicPointBridgeConst d * M` on `symParabolicCylinder r z₀`. -/
theorem setLAverage_symParabolicCylinder_le_of_closedBall_parabolicPoint
    {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 < r)
    {z₀ : ℝ × EuclideanSpace ℝ (Fin d)} {g : ParabolicPoint (Fin d) → ℝ}
    (hg : IntegrableOn g (Metric.closedBall (toParabolicPoint z₀) r) volume)
    {M : ℝ≥0∞}
    (hM : ⨍⁻ p in Metric.closedBall (toParabolicPoint z₀) r,
      ‖g p - ⨍ q in Metric.closedBall (toParabolicPoint z₀) r, g q‖ₑ ≤ M) :
    ⨍⁻ z in symParabolicCylinder r z₀,
      ‖g (toParabolicPoint z) - ⨍ w in symParabolicCylinder r z₀, g (toParabolicPoint w)‖ₑ ≤
      parabolicPointBridgeConst d * M := by
  let e := toParabolicPointMeasurableEquiv d
  set Q := symParabolicCylinder r z₀
  set B := Metric.closedBall (toParabolicPoint z₀) r
  set S := e '' Q
  have hmp : MeasurePreserving e volume volume := by
    simpa [e] using measurePreserving_toParabolicPoint d
  have hmap : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).map e = (1 : ℝ≥0∞) • volume := by
    rw [hmp.map_eq, one_smul]
  have hpre : e ⁻¹' S = Q := e.preimage_image Q
  have htrans : ⨍⁻ z in Q, ‖g (toParabolicPoint z) - ⨍ w in Q, g (toParabolicPoint w)‖ₑ =
      ⨍⁻ p in S, ‖g p - ⨍ q in S, g q‖ₑ := by
    have h := TauCeti.setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul
      hmap one_ne_zero ENNReal.one_ne_top g S
    rwa [hpre, coe_toParabolicPointMeasurableEquiv] at h
  have hSB : S ⊆ B := by
    simpa [S, e, coe_toParabolicPointMeasurableEquiv] using
      image_toParabolicPoint_symParabolicCylinder_subset_closedBall hr z₀
  have hvolS : volume S = volume Q := by
    rw [← hpre, hmp.measure_preimage
      (e.measurableSet_image.2 (measurableSet_symParabolicCylinder r z₀)).nullMeasurableSet]
  have hBtop : volume B ≠ ⊤ := by
    rw [ParabolicPoint.volume_closedBall _ hr.le]
    exact ENNReal.ofReal_ne_top
  have hS0 : volume S ≠ 0 := by
    rw [hvolS]
    exact (volume_symParabolicCylinder_pos hr z₀).ne'
  have hratio : volume B / volume S ≤ ENNReal.ofReal (2 * Real.sqrt d ^ d) := by
    rw [hvolS]
    exact ENNReal.div_le_of_le_mul (volume_closedBall_toParabolicPoint_le hr z₀)
  rw [htrans]
  calc ⨍⁻ p in S, ‖g p - ⨍ q in S, g q‖ₑ
      ≤ 2 * ⨍⁻ p in S, ‖g p - ⨍ q in B, g q‖ₑ :=
        TauCeti.setLAverage_enorm_sub_setAverage_le (hg.mono_set hSB) _
    _ ≤ 2 * (volume B / volume S * ⨍⁻ p in B, ‖g p - ⨍ q in B, g q‖ₑ) := by
        gcongr
        exact TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hSB hBtop
    _ ≤ 2 * (ENNReal.ofReal (2 * Real.sqrt d ^ d) * M) := by gcongr
    _ = parabolicPointBridgeConst d * M := by
        rw [parabolicPointBridgeConst, show (4 : ℝ) * Real.sqrt d ^ d =
          2 * (2 * Real.sqrt d ^ d) by ring,
          ENNReal.ofReal_mul zero_le_two (q := 2 * Real.sqrt d ^ d),
          ENNReal.ofReal_ofNat, mul_assoc]

end ParabolicPointBridge

/-! ### Monotone and dominated convergence on symmetric cylinders -/

section MonotoneConvergence

/-- Dominated nonnegative convergence on a symmetric parabolic cylinder: if `0 ≤ F n z ≤ f z` and
`F n z → f z` pointwise on `Q = symParabolicCylinder r z₀`, each `F n` is a.e. strongly measurable
on `Q`, and `f` is integrable on `Q`, then a uniform bound `B` on the mean oscillations of `F n`
on `Q` passes to `f`. -/
theorem setLAverage_symParabolicCylinder_le_of_tendsto_of_nonneg_le {d : ℕ}
    {r : ℝ} {z₀ : ℝ × EuclideanSpace ℝ (Fin d)}
    {F : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (symParabolicCylinder r z₀)))
    (hf_int : IntegrableOn f (symParabolicCylinder r z₀) volume)
    (hF_nonneg : ∀ n, ∀ z ∈ symParabolicCylinder r z₀, 0 ≤ F n z)
    (hF_le : ∀ n, ∀ z ∈ symParabolicCylinder r z₀, F n z ≤ f z)
    (hF_tendsto : ∀ z ∈ symParabolicCylinder r z₀, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)))
    {B : ℝ≥0∞}
    (hB : ∀ n, ⨍⁻ z in symParabolicCylinder r z₀,
      ‖F n z - ⨍ w in symParabolicCylinder r z₀, F n w‖ₑ ≤ B) :
    ⨍⁻ z in symParabolicCylinder r z₀,
      ‖f z - ⨍ w in symParabolicCylinder r z₀, f w‖ₑ ≤ B := by
  set Q := symParabolicCylinder r z₀
  rcases le_or_gt r 0 with hr | hr
  · simp [Q, symParabolicCylinder_of_nonpos hr]
  have hQ_meas : MeasurableSet Q := measurableSet_symParabolicCylinder r z₀
  have hQ0 : volume Q ≠ 0 := (volume_symParabolicCylinder_pos hr z₀).ne'
  have hQtop : volume Q ≠ ⊤ := volume_symParabolicCylinder_ne_top r z₀
  have hdom : ∀ n, ∀ᵐ z ∂volume.restrict Q, ‖F n z‖ ≤ ‖f z‖ := fun n ↦ by
    filter_upwards [ae_restrict_mem hQ_meas] with z hz
    rw [Real.norm_of_nonneg (hF_nonneg n z hz), Real.norm_of_nonneg
      ((hF_nonneg n z hz).trans (hF_le n z hz))]
    exact hF_le n z hz
  have hint_lim : Tendsto (fun n ↦ ∫ w in Q, F n w) atTop (𝓝 (∫ w in Q, f w)) :=
    tendsto_integral_of_dominated_convergence (fun z ↦ ‖f z‖) hF_meas hf_int.norm hdom
      (by filter_upwards [ae_restrict_mem hQ_meas] with z hz using hF_tendsto z hz)
  have havg_lim : Tendsto (fun n ↦ ⨍ w in Q, F n w) atTop (𝓝 (⨍ w in Q, f w)) := by
    simp only [setAverage_eq, smul_eq_mul]
    exact hint_lim.const_mul _
  have hae_liminf : ∀ᵐ z ∂volume.restrict Q,
      ‖f z - ⨍ w in Q, f w‖ₑ =
        liminf (fun n ↦ ‖F n z - ⨍ w in Q, F n w‖ₑ) atTop := by
    filter_upwards [ae_restrict_mem hQ_meas] with z hz
    have hsub : Tendsto (fun n ↦ F n z - ⨍ w in Q, F n w) atTop (𝓝 (f z - ⨍ w in Q, f w)) :=
      (hF_tendsto z hz).sub havg_lim
    have henorm : Tendsto (fun n ↦ ‖F n z - ⨍ w in Q, F n w‖ₑ) atTop
        (𝓝 ‖f z - ⨍ w in Q, f w‖ₑ) := by
      have hcomp := (ENNReal.continuous_ofReal.comp continuous_norm).continuousAt.tendsto.comp hsub
      rw [Function.comp_apply, ofReal_norm] at hcomp
      exact hcomp.congr fun n ↦ ofReal_norm (F n z - ⨍ w in Q, F n w)
    exact henorm.liminf_eq.symm
  rw [setLAverage_eq, ENNReal.div_le_iff hQ0 hQtop]
  calc ∫⁻ z in Q, ‖f z - ⨍ w in Q, f w‖ₑ
      = ∫⁻ z in Q, liminf (fun n ↦ ‖F n z - ⨍ w in Q, F n w‖ₑ) atTop :=
        lintegral_congr_ae hae_liminf
    _ ≤ liminf (fun n ↦ ∫⁻ z in Q, ‖F n z - ⨍ w in Q, F n w‖ₑ) atTop :=
        lintegral_liminf_le' fun n ↦ ((hF_meas n).sub aestronglyMeasurable_const).eNorm
    _ ≤ B * volume Q := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
        have hn := hB n
        rwa [setLAverage_eq, ENNReal.div_le_iff hQ0 hQtop] at hn

/-- Monotone convergence on a symmetric parabolic cylinder: if `0 ≤ F n z`, `n ↦ F n z` is
monotone and converges to `f z` for every `z ∈ Q = symParabolicCylinder r z₀`, each `F n` is a.e.
strongly measurable on `Q`, and `f` is integrable on `Q`, then a uniform bound `B` on the mean
oscillations of `F n` on `Q` passes to `f`. -/
theorem setLAverage_symParabolicCylinder_le_of_monotone_tendsto {d : ℕ}
    {r : ℝ} {z₀ : ℝ × EuclideanSpace ℝ (Fin d)}
    {F : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (symParabolicCylinder r z₀)))
    (hf_int : IntegrableOn f (symParabolicCylinder r z₀) volume)
    (hF_nonneg : ∀ n, ∀ z ∈ symParabolicCylinder r z₀, 0 ≤ F n z)
    (hF_mono : ∀ z ∈ symParabolicCylinder r z₀, Monotone (fun n ↦ F n z))
    (hF_tendsto : ∀ z ∈ symParabolicCylinder r z₀, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)))
    {B : ℝ≥0∞}
    (hB : ∀ n, ⨍⁻ z in symParabolicCylinder r z₀,
      ‖F n z - ⨍ w in symParabolicCylinder r z₀, F n w‖ₑ ≤ B) :
    ⨍⁻ z in symParabolicCylinder r z₀,
      ‖f z - ⨍ w in symParabolicCylinder r z₀, f w‖ₑ ≤ B :=
  setLAverage_symParabolicCylinder_le_of_tendsto_of_nonneg_le hF_meas hf_int hF_nonneg
    (fun n z hz ↦ (hF_mono z hz).ge_of_tendsto (hF_tendsto z hz) n) hF_tendsto hB

/-- Domain-level monotone convergence for `parabolicBMOSeminormOn`. -/
theorem parabolicBMOSeminormOn_le_of_monotone_tendsto {d : ℕ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {F : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict Ω))
    (hf_int : ∀ z₀ r, 0 < r → symParabolicCylinder r z₀ ⊆ Ω →
      IntegrableOn f (symParabolicCylinder r z₀) volume)
    (hF_nonneg : ∀ n, ∀ z ∈ Ω, 0 ≤ F n z)
    (hF_mono : ∀ z ∈ Ω, Monotone (fun n ↦ F n z))
    (hF_tendsto : ∀ z ∈ Ω, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)))
    {B : ℝ≥0∞}
    (hB : ∀ n, parabolicBMOSeminormOn (F n) Ω ≤ B) :
    parabolicBMOSeminormOn f Ω ≤ B := by
  refine parabolicBMOSeminormOn_le_iff.2 fun z₀ r hr hQ ↦ ?_
  exact setLAverage_symParabolicCylinder_le_of_monotone_tendsto
    (fun n ↦ (hF_meas n).mono_set hQ) (hf_int z₀ r hr hQ)
    (fun n z hz ↦ hF_nonneg n z (hQ hz))
    (fun z hz ↦ hF_mono z (hQ hz))
    (fun z hz ↦ hF_tendsto z (hQ hz))
    (fun n ↦ (setLAverage_symParabolicCylinder_le_parabolicBMOSeminormOn (F n) hr hQ).trans (hB n))

end MonotoneConvergence

end PaperLib.ParabolicBMO

end
