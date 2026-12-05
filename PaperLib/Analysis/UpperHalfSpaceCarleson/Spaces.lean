module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.Defs

/-!
# Upper Half-Space Carleson, Bloch, Thermic Besov, and Kato Spaces

This module defines the nine harmonic and caloric Carleson, Bloch, thermic Besov, heat-Carleson
initial-data, and Kato solution seminorms and membership predicates on finite-dimensional real
inner product spaces, together with `[Nontrivial]` non-vacuity and non-tautology witnesses.

## Main declarations

* `MeasureTheory.harmonicBlochSeminorm`, `MeasureTheory.MemHarmonicBloch`,
  `MeasureTheory.caloricBlochSeminorm`, `MeasureTheory.MemCaloricBloch`.
* `MeasureTheory.harmonicCarlesonSeminorm`, `MeasureTheory.MemHarmonicCarleson`,
  `MeasureTheory.scaledHarmonicCarlesonSeminorm`, `MeasureTheory.MemScaledHarmonicCarleson`,
  `MeasureTheory.caloricCarlesonSeminorm`, `MeasureTheory.MemCaloricCarleson`,
  `MeasureTheory.scaledCaloricCarlesonSeminorm`, `MeasureTheory.MemScaledCaloricCarleson`.
* `MeasureTheory.homBesovNegOneInftySeminorm`, `MeasureTheory.MemHomBesovNegOneInfty`,
  `MeasureTheory.heatCarlesonInitialSeminorm`, `MeasureTheory.MemHeatCarlesonInitial`,
  `MeasureTheory.katoSolutionSeminorm`, `MeasureTheory.MemKatoSolution`.
* `MeasureTheory.witnesses_upperHalfSpaceCarleson`.
-/

@[expose] public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Module Set
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

private lemma ennrpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-! ### 3. Carleson, Bloch, Thermic Besov, and Kato Seminorms
(`def:uhc-carleson-bloch`, `def:uhc-besov-kato`) -/

section BlochSeminorms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **harmonic Bloch seminorm** `‖u‖_{HB} = sup_{x, t > 0} t |∇_{x, t} u(x, t)|`. -/
def harmonicBlochSeminorm (u : E → ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (x : E) (t : ℝ) (_ : 0 < t), ENNReal.ofReal (t * Real.sqrt (totalGradNormSq u x t))

theorem harmonicBlochSeminorm_def (u : E → ℝ → ℝ) :
    harmonicBlochSeminorm u =
      ⨆ (x : E) (t : ℝ) (_ : 0 < t), ENNReal.ofReal (t * Real.sqrt (totalGradNormSq u x t)) := rfl

theorem le_harmonicBlochSeminorm {u : E → ℝ → ℝ} (x : E) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t * Real.sqrt (totalGradNormSq u x t)) ≤ harmonicBlochSeminorm u :=
  le_iSup₂_of_le x t (le_iSup_of_le ht le_rfl)

theorem harmonicBlochSeminorm_le_iff {u : E → ℝ → ℝ} {C : ℝ≥0∞} :
    harmonicBlochSeminorm u ≤ C ↔
      ∀ (x : E) (t : ℝ), 0 < t → ENNReal.ofReal (t * Real.sqrt (totalGradNormSq u x t)) ≤ C := by
  simp only [harmonicBlochSeminorm_def, iSup_le_iff]

@[simp] theorem harmonicBlochSeminorm_zero : harmonicBlochSeminorm (0 : E → ℝ → ℝ) = 0 := by
  simp [harmonicBlochSeminorm_def]

@[simp] theorem harmonicBlochSeminorm_const (c : ℝ) :
    harmonicBlochSeminorm (fun (_ : E) (_ : ℝ) ↦ c) = 0 := by simp [harmonicBlochSeminorm_def]

/-- The **caloric Bloch seminorm** `‖u‖_{CB} = sup_{x, t > 0} √t |∇_x u(x, t)|`. -/
def caloricBlochSeminorm (u : E → ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (x : E) (t : ℝ) (_ : 0 < t), ENNReal.ofReal (Real.sqrt t * Real.sqrt (spatialGradNormSq u x t))

theorem caloricBlochSeminorm_def (u : E → ℝ → ℝ) :
    caloricBlochSeminorm u =
      ⨆ (x : E) (t : ℝ) (_ : 0 < t),
        ENNReal.ofReal (Real.sqrt t * Real.sqrt (spatialGradNormSq u x t)) := rfl

theorem le_caloricBlochSeminorm {u : E → ℝ → ℝ} (x : E) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (Real.sqrt t * Real.sqrt (spatialGradNormSq u x t)) ≤
      caloricBlochSeminorm u :=
  le_iSup₂_of_le x t (le_iSup_of_le ht le_rfl)

theorem caloricBlochSeminorm_le_iff {u : E → ℝ → ℝ} {C : ℝ≥0∞} :
    caloricBlochSeminorm u ≤ C ↔
      ∀ (x : E) (t : ℝ), 0 < t →
        ENNReal.ofReal (Real.sqrt t * Real.sqrt (spatialGradNormSq u x t)) ≤ C := by
  simp only [caloricBlochSeminorm_def, iSup_le_iff]

@[simp] theorem caloricBlochSeminorm_zero : caloricBlochSeminorm (0 : E → ℝ → ℝ) = 0 := by
  simp [caloricBlochSeminorm_def]

@[simp] theorem caloricBlochSeminorm_const (c : ℝ) :
    caloricBlochSeminorm (fun (_ : E) (_ : ℝ) ↦ c) = 0 := by simp [caloricBlochSeminorm_def]

variable [FiniteDimensional ℝ E]

/-- Membership in the harmonic Bloch space `HB(E × (0, ∞))`. -/
def MemHarmonicBloch (u : E → ℝ → ℝ) : Prop :=
  IsHarmonicOnUpperHalfSpace u ∧ harmonicBlochSeminorm u < ⊤

theorem memHarmonicBloch_def (u : E → ℝ → ℝ) :
    MemHarmonicBloch u = (IsHarmonicOnUpperHalfSpace u ∧ harmonicBlochSeminorm u < ⊤) := rfl

@[simp, grind =] theorem memHarmonicBloch_iff {u : E → ℝ → ℝ} :
    MemHarmonicBloch u ↔ IsHarmonicOnUpperHalfSpace u ∧ harmonicBlochSeminorm u < ⊤ := Iff.rfl

theorem memHarmonicBloch_zero : MemHarmonicBloch (0 : E → ℝ → ℝ) :=
  ⟨isHarmonicOnUpperHalfSpace_zero, by simp⟩

theorem memHarmonicBloch_const (c : ℝ) : MemHarmonicBloch (fun (_ : E) (_ : ℝ) ↦ c) :=
  ⟨isHarmonicOnUpperHalfSpace_const c, by simp⟩

/-- Membership in the caloric Bloch space `CB(E × (0, ∞))`. -/
def MemCaloricBloch (u : E → ℝ → ℝ) : Prop :=
  IsCaloricOnUpperHalfSpace u ∧ caloricBlochSeminorm u < ⊤

theorem memCaloricBloch_def (u : E → ℝ → ℝ) :
    MemCaloricBloch u = (IsCaloricOnUpperHalfSpace u ∧ caloricBlochSeminorm u < ⊤) := rfl

@[simp, grind =] theorem memCaloricBloch_iff {u : E → ℝ → ℝ} :
    MemCaloricBloch u ↔ IsCaloricOnUpperHalfSpace u ∧ caloricBlochSeminorm u < ⊤ := Iff.rfl

theorem memCaloricBloch_zero : MemCaloricBloch (0 : E → ℝ → ℝ) :=
  ⟨isCaloricOnUpperHalfSpace_zero, by simp⟩

theorem memCaloricBloch_const (c : ℝ) : MemCaloricBloch (fun (_ : E) (_ : ℝ) ↦ c) :=
  ⟨isCaloricOnUpperHalfSpace_const c, by simp⟩

end BlochSeminorms

section CarlesonAndKato

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **harmonic Carleson seminorm** `‖u‖_{H^{α, 2}}`:
`(sup_{x₀, r > 0} r^{-(2α + n)} ∫_{B(x₀, r)} ∫_0^r |∇_{x, t} u(x, t)|² t dt dx)^{1/2}`. -/
def harmonicCarlesonSeminorm (α : ℝ) (u : E → ℝ → ℝ) : ℝ≥0∞ :=
  (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
    ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (totalGradNormSq u x t * t)) ^
    (1 / 2 : ℝ)

theorem harmonicCarlesonSeminorm_def (α : ℝ) (u : E → ℝ → ℝ) :
    harmonicCarlesonSeminorm α u =
      (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (totalGradNormSq u x t * t)) ^
        (1 / 2 : ℝ) := rfl

theorem harmonicCarlesonSeminorm_sq (α : ℝ) (u : E → ℝ → ℝ) :
    harmonicCarlesonSeminorm α u ^ 2 =
      ⨆ (x₀ : E) (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (totalGradNormSq u x t * t) :=
  ennrpow_half_sq _

theorem le_harmonicCarlesonSeminorm_sq {α : ℝ} {u : E → ℝ → ℝ} (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
      ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (totalGradNormSq u x t * t) ≤
      harmonicCarlesonSeminorm α u ^ 2 := by
  rw [harmonicCarlesonSeminorm_sq]; exact le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)

theorem harmonicCarlesonSeminorm_sq_le_iff {α : ℝ} {u : E → ℝ → ℝ} {C : ℝ≥0∞} :
    harmonicCarlesonSeminorm α u ^ 2 ≤ C ↔
      ∀ (x₀ : E) (r : ℝ), 0 < r → ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (totalGradNormSq u x t * t) ≤ C :=
  by simp only [harmonicCarlesonSeminorm_sq, iSup_le_iff]

@[simp] theorem harmonicCarlesonSeminorm_zero (α : ℝ) :
    harmonicCarlesonSeminorm α (0 : E → ℝ → ℝ) = 0 := by simp [harmonicCarlesonSeminorm_def]

@[simp] theorem harmonicCarlesonSeminorm_const (α c : ℝ) :
    harmonicCarlesonSeminorm α (fun (_ : E) (_ : ℝ) ↦ c) = 0 := by
  simp [harmonicCarlesonSeminorm_def]

/-- Membership in the harmonic Carleson space `H^{α, 2}(E × (0, ∞))`. -/
def MemHarmonicCarleson (α : ℝ) (u : E → ℝ → ℝ) : Prop :=
  IsHarmonicOnUpperHalfSpace u ∧ harmonicCarlesonSeminorm α u < ⊤

theorem memHarmonicCarleson_def (α : ℝ) (u : E → ℝ → ℝ) :
    MemHarmonicCarleson α u = (IsHarmonicOnUpperHalfSpace u ∧ harmonicCarlesonSeminorm α u < ⊤) :=
  rfl

@[simp, grind =] theorem memHarmonicCarleson_iff {α : ℝ} {u : E → ℝ → ℝ} :
    MemHarmonicCarleson α u ↔ IsHarmonicOnUpperHalfSpace u ∧ harmonicCarlesonSeminorm α u < ⊤ :=
  Iff.rfl

theorem memHarmonicCarleson_zero (α : ℝ) : MemHarmonicCarleson α (0 : E → ℝ → ℝ) :=
  ⟨isHarmonicOnUpperHalfSpace_zero, by simp⟩

theorem memHarmonicCarleson_const (α c : ℝ) : MemHarmonicCarleson α (fun (_ : E) (_ : ℝ) ↦ c) :=
  ⟨isHarmonicOnUpperHalfSpace_const c, by simp⟩

/-- The **scaling-invariant harmonic Carleson seminorm** `‖u‖_{ℋ^{α, 2}}`:
`(sup_{x₀, r > 0} r^{-(2α + n)} ∫_{B(x₀, r)} ∫_0^r |∇_{x, t} u(x, t)|² t^{1 + 2α} dt dx)^{1/2}`. -/
def scaledHarmonicCarlesonSeminorm (α : ℝ) (u : E → ℝ → ℝ) : ℝ≥0∞ :=
  (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
    ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
      ENNReal.ofReal (totalGradNormSq u x t * t ^ (1 + 2 * α))) ^ (1 / 2 : ℝ)

theorem scaledHarmonicCarlesonSeminorm_def (α : ℝ) (u : E → ℝ → ℝ) :
    scaledHarmonicCarlesonSeminorm α u =
      (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq u x t * t ^ (1 + 2 * α))) ^ (1 / 2 : ℝ) := rfl

theorem scaledHarmonicCarlesonSeminorm_sq (α : ℝ) (u : E → ℝ → ℝ) :
    scaledHarmonicCarlesonSeminorm α u ^ 2 =
      ⨆ (x₀ : E) (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq u x t * t ^ (1 + 2 * α)) := ennrpow_half_sq _

theorem le_scaledHarmonicCarlesonSeminorm_sq {α : ℝ} {u : E → ℝ → ℝ} (x₀ : E) {r : ℝ}
    (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
      ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (totalGradNormSq u x t * t ^ (1 + 2 * α)) ≤
      scaledHarmonicCarlesonSeminorm α u ^ 2 := by
  rw [scaledHarmonicCarlesonSeminorm_sq]; exact le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)

theorem scaledHarmonicCarlesonSeminorm_sq_le_iff {α : ℝ} {u : E → ℝ → ℝ} {C : ℝ≥0∞} :
    scaledHarmonicCarlesonSeminorm α u ^ 2 ≤ C ↔
      ∀ (x₀ : E) (r : ℝ), 0 < r → ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq u x t * t ^ (1 + 2 * α)) ≤ C := by
  simp only [scaledHarmonicCarlesonSeminorm_sq, iSup_le_iff]

@[simp] theorem scaledHarmonicCarlesonSeminorm_zero (α : ℝ) :
    scaledHarmonicCarlesonSeminorm α (0 : E → ℝ → ℝ) = 0 := by
  simp [scaledHarmonicCarlesonSeminorm_def]

@[simp] theorem scaledHarmonicCarlesonSeminorm_const (α c : ℝ) :
    scaledHarmonicCarlesonSeminorm α (fun (_ : E) (_ : ℝ) ↦ c) = 0 := by
  simp [scaledHarmonicCarlesonSeminorm_def]

/-- At `α = 0`, `scaledHarmonicCarlesonSeminorm` coincides with `harmonicCarlesonSeminorm`. -/
theorem scaledHarmonicCarlesonSeminorm_zero_param (u : E → ℝ → ℝ) :
    scaledHarmonicCarlesonSeminorm 0 u = harmonicCarlesonSeminorm 0 u := by
  simp [scaledHarmonicCarlesonSeminorm_def, harmonicCarlesonSeminorm_def]

/-- Membership in the scaling-invariant harmonic Carleson space `ℋ^{α, 2}(E × (0, ∞))`. -/
def MemScaledHarmonicCarleson (α : ℝ) (u : E → ℝ → ℝ) : Prop :=
  IsHarmonicOnUpperHalfSpace u ∧ scaledHarmonicCarlesonSeminorm α u < ⊤

theorem memScaledHarmonicCarleson_def (α : ℝ) (u : E → ℝ → ℝ) :
    MemScaledHarmonicCarleson α u =
      (IsHarmonicOnUpperHalfSpace u ∧ scaledHarmonicCarlesonSeminorm α u < ⊤) := rfl

@[simp, grind =] theorem memScaledHarmonicCarleson_iff {α : ℝ} {u : E → ℝ → ℝ} :
    MemScaledHarmonicCarleson α u ↔
      IsHarmonicOnUpperHalfSpace u ∧ scaledHarmonicCarlesonSeminorm α u < ⊤ := Iff.rfl

theorem memScaledHarmonicCarleson_zero (α : ℝ) : MemScaledHarmonicCarleson α (0 : E → ℝ → ℝ) :=
  ⟨isHarmonicOnUpperHalfSpace_zero, by simp⟩

theorem memScaledHarmonicCarleson_const (α c : ℝ) :
    MemScaledHarmonicCarleson α (fun (_ : E) (_ : ℝ) ↦ c) :=
  ⟨isHarmonicOnUpperHalfSpace_const c, by simp⟩

/-- The **caloric Carleson seminorm** `‖u‖_{T^{α, 2}}`:
`(sup_{x₀, r > 0} r^{-(2α + n)} ∫_{B(x₀, r)} ∫_0^{r²} |∇_x u(x, t)|² dt dx)^{1/2}`. -/
def caloricCarlesonSeminorm (α : ℝ) (u : E → ℝ → ℝ) : ℝ≥0∞ :=
  (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
    ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (spatialGradNormSq u x t)) ^
    (1 / 2 : ℝ)

theorem caloricCarlesonSeminorm_def (α : ℝ) (u : E → ℝ → ℝ) :
    caloricCarlesonSeminorm α u =
      (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (spatialGradNormSq u x t)) ^
        (1 / 2 : ℝ) := rfl

theorem caloricCarlesonSeminorm_sq (α : ℝ) (u : E → ℝ → ℝ) :
    caloricCarlesonSeminorm α u ^ 2 =
      ⨆ (x₀ : E) (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (spatialGradNormSq u x t) :=
  ennrpow_half_sq _

theorem le_caloricCarlesonSeminorm_sq {α : ℝ} {u : E → ℝ → ℝ} (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
      ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (spatialGradNormSq u x t) ≤
      caloricCarlesonSeminorm α u ^ 2 := by
  rw [caloricCarlesonSeminorm_sq]; exact le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)

theorem caloricCarlesonSeminorm_sq_le_iff {α : ℝ} {u : E → ℝ → ℝ} {C : ℝ≥0∞} :
    caloricCarlesonSeminorm α u ^ 2 ≤ C ↔
      ∀ (x₀ : E) (r : ℝ), 0 < r → ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
          ENNReal.ofReal (spatialGradNormSq u x t) ≤ C := by
  simp only [caloricCarlesonSeminorm_sq, iSup_le_iff]

@[simp] theorem caloricCarlesonSeminorm_zero (α : ℝ) :
    caloricCarlesonSeminorm α (0 : E → ℝ → ℝ) = 0 := by simp [caloricCarlesonSeminorm_def]

@[simp] theorem caloricCarlesonSeminorm_const (α c : ℝ) :
    caloricCarlesonSeminorm α (fun (_ : E) (_ : ℝ) ↦ c) = 0 := by simp [caloricCarlesonSeminorm_def]

/-- Membership in the caloric Carleson space `T^{α, 2}(E × (0, ∞))`. -/
def MemCaloricCarleson (α : ℝ) (u : E → ℝ → ℝ) : Prop :=
  IsCaloricOnUpperHalfSpace u ∧ caloricCarlesonSeminorm α u < ⊤

theorem memCaloricCarleson_def (α : ℝ) (u : E → ℝ → ℝ) :
    MemCaloricCarleson α u = (IsCaloricOnUpperHalfSpace u ∧ caloricCarlesonSeminorm α u < ⊤) := rfl

@[simp, grind =] theorem memCaloricCarleson_iff {α : ℝ} {u : E → ℝ → ℝ} :
    MemCaloricCarleson α u ↔ IsCaloricOnUpperHalfSpace u ∧ caloricCarlesonSeminorm α u < ⊤ :=
  Iff.rfl

theorem memCaloricCarleson_zero (α : ℝ) : MemCaloricCarleson α (0 : E → ℝ → ℝ) :=
  ⟨isCaloricOnUpperHalfSpace_zero, by simp⟩

theorem memCaloricCarleson_const (α c : ℝ) : MemCaloricCarleson α (fun (_ : E) (_ : ℝ) ↦ c) :=
  ⟨isCaloricOnUpperHalfSpace_const c, by simp⟩

/-- The **scaling-invariant caloric Carleson seminorm** `‖u‖_{𝒯^{α, 2}}`:
`(sup_{x₀, r > 0} r^{-(2α + n)} ∫_{B(x₀, r)} ∫_0^{r²} |∇_x u(x, t)|² t^α dt dx)^{1/2}`. -/
def scaledCaloricCarlesonSeminorm (α : ℝ) (u : E → ℝ → ℝ) : ℝ≥0∞ :=
  (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
    ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
      ENNReal.ofReal (spatialGradNormSq u x t * t ^ α)) ^ (1 / 2 : ℝ)

theorem scaledCaloricCarlesonSeminorm_def (α : ℝ) (u : E → ℝ → ℝ) :
    scaledCaloricCarlesonSeminorm α u =
      (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
          ENNReal.ofReal (spatialGradNormSq u x t * t ^ α)) ^ (1 / 2 : ℝ) := rfl

theorem scaledCaloricCarlesonSeminorm_sq (α : ℝ) (u : E → ℝ → ℝ) :
    scaledCaloricCarlesonSeminorm α u ^ 2 =
      ⨆ (x₀ : E) (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
          ENNReal.ofReal (spatialGradNormSq u x t * t ^ α) := ennrpow_half_sq _

theorem le_scaledCaloricCarlesonSeminorm_sq {α : ℝ} {u : E → ℝ → ℝ} (x₀ : E) {r : ℝ}
    (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
      ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (spatialGradNormSq u x t * t ^ α) ≤
      scaledCaloricCarlesonSeminorm α u ^ 2 := by
  rw [scaledCaloricCarlesonSeminorm_sq]; exact le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)

theorem scaledCaloricCarlesonSeminorm_sq_le_iff {α : ℝ} {u : E → ℝ → ℝ} {C : ℝ≥0∞} :
    scaledCaloricCarlesonSeminorm α u ^ 2 ≤ C ↔
      ∀ (x₀ : E) (r : ℝ), 0 < r → ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
          ENNReal.ofReal (spatialGradNormSq u x t * t ^ α) ≤ C := by
  simp only [scaledCaloricCarlesonSeminorm_sq, iSup_le_iff]

@[simp] theorem scaledCaloricCarlesonSeminorm_zero (α : ℝ) :
    scaledCaloricCarlesonSeminorm α (0 : E → ℝ → ℝ) = 0 := by
  simp [scaledCaloricCarlesonSeminorm_def]

@[simp] theorem scaledCaloricCarlesonSeminorm_const (α c : ℝ) :
    scaledCaloricCarlesonSeminorm α (fun (_ : E) (_ : ℝ) ↦ c) = 0 := by
  simp [scaledCaloricCarlesonSeminorm_def]

/-- At `α = 0`, `scaledCaloricCarlesonSeminorm` coincides with `caloricCarlesonSeminorm`. -/
theorem scaledCaloricCarlesonSeminorm_zero_param (u : E → ℝ → ℝ) :
    scaledCaloricCarlesonSeminorm 0 u = caloricCarlesonSeminorm 0 u := by
  simp [scaledCaloricCarlesonSeminorm_def, caloricCarlesonSeminorm_def]

/-- Membership in the scaling-invariant caloric Carleson space `𝒯^{α, 2}(E × (0, ∞))`. -/
def MemScaledCaloricCarleson (α : ℝ) (u : E → ℝ → ℝ) : Prop :=
  IsCaloricOnUpperHalfSpace u ∧ scaledCaloricCarlesonSeminorm α u < ⊤

theorem memScaledCaloricCarleson_def (α : ℝ) (u : E → ℝ → ℝ) :
    MemScaledCaloricCarleson α u =
      (IsCaloricOnUpperHalfSpace u ∧ scaledCaloricCarlesonSeminorm α u < ⊤) := rfl

@[simp, grind =] theorem memScaledCaloricCarleson_iff {α : ℝ} {u : E → ℝ → ℝ} :
    MemScaledCaloricCarleson α u ↔
      IsCaloricOnUpperHalfSpace u ∧ scaledCaloricCarlesonSeminorm α u < ⊤ := Iff.rfl

theorem memScaledCaloricCarleson_zero (α : ℝ) : MemScaledCaloricCarleson α (0 : E → ℝ → ℝ) :=
  ⟨isCaloricOnUpperHalfSpace_zero, by simp⟩

theorem memScaledCaloricCarleson_const (α c : ℝ) :
    MemScaledCaloricCarleson α (fun (_ : E) (_ : ℝ) ↦ c) :=
  ⟨isCaloricOnUpperHalfSpace_const c, by simp⟩

/-- The **homogeneous Besov seminorm** `‖f‖_{Ḃ^{-1, ∞}_∞} = sup_{x, t > 0} √t |e^{tΔ} f(x)|`. -/
def homBesovNegOneInftySeminorm (f : E → ℝ) : ℝ≥0∞ :=
  ⨆ (x : E) (t : ℝ) (_ : 0 < t), ENNReal.ofReal (Real.sqrt t * |heatExtension f x t|)

theorem homBesovNegOneInftySeminorm_def (f : E → ℝ) :
    homBesovNegOneInftySeminorm f =
      ⨆ (x : E) (t : ℝ) (_ : 0 < t), ENNReal.ofReal (Real.sqrt t * |heatExtension f x t|) := rfl

theorem le_homBesovNegOneInftySeminorm {f : E → ℝ} (x : E) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (Real.sqrt t * |heatExtension f x t|) ≤ homBesovNegOneInftySeminorm f :=
  le_iSup₂_of_le x t (le_iSup_of_le ht le_rfl)

theorem homBesovNegOneInftySeminorm_le_iff {f : E → ℝ} {C : ℝ≥0∞} :
    homBesovNegOneInftySeminorm f ≤ C ↔
      ∀ (x : E) (t : ℝ), 0 < t → ENNReal.ofReal (Real.sqrt t * |heatExtension f x t|) ≤ C := by
  simp only [homBesovNegOneInftySeminorm_def, iSup_le_iff]

@[simp] theorem homBesovNegOneInftySeminorm_zero :
    homBesovNegOneInftySeminorm (0 : E → ℝ) = 0 := by simp [homBesovNegOneInftySeminorm_def]

/-- Membership in the thermic homogeneous Besov space `Ḃ^{-1, ∞}_∞(E)`. -/
def MemHomBesovNegOneInfty (f : E → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧ homBesovNegOneInftySeminorm f < ⊤

theorem memHomBesovNegOneInfty_def (f : E → ℝ) :
    MemHomBesovNegOneInfty f =
      (AEStronglyMeasurable f volume ∧ homBesovNegOneInftySeminorm f < ⊤) := rfl

@[simp, grind =] theorem memHomBesovNegOneInfty_iff {f : E → ℝ} :
    MemHomBesovNegOneInfty f ↔
      AEStronglyMeasurable f volume ∧ homBesovNegOneInftySeminorm f < ⊤ := Iff.rfl

theorem memHomBesovNegOneInfty_zero : MemHomBesovNegOneInfty (0 : E → ℝ) :=
  ⟨aestronglyMeasurable_zero, by simp⟩

/-- The **heat-Carleson initial-data seminorm** `‖f‖_{n + 2α, -1, T}` for `T ∈ (0, ∞]`:
`(sup_{x₀, 0 < r < √T} r^{-(2α + n)} ∫_0^{r²} ∫_{B(x₀, r)} |e^{tΔ} f(y)|² t^α dy dt)^{1/2}`. -/
def heatCarlesonInitialSeminorm (α : ℝ) (T : ℝ≥0∞) (f : E → ℝ) : ℝ≥0∞ :=
  (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r) (_ : ENNReal.ofReal (r ^ 2) < T),
    ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
      ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
        ENNReal.ofReal (|heatExtension f y t| ^ 2 * t ^ α)) ^ (1 / 2 : ℝ)

theorem heatCarlesonInitialSeminorm_def (α : ℝ) (T : ℝ≥0∞) (f : E → ℝ) :
    heatCarlesonInitialSeminorm α T f =
      (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r) (_ : ENNReal.ofReal (r ^ 2) < T),
        ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
          ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
            ENNReal.ofReal (|heatExtension f y t| ^ 2 * t ^ α)) ^ (1 / 2 : ℝ) := rfl

theorem heatCarlesonInitialSeminorm_sq (α : ℝ) (T : ℝ≥0∞) (f : E → ℝ) :
    heatCarlesonInitialSeminorm α T f ^ 2 =
      ⨆ (x₀ : E) (r : ℝ) (_ : 0 < r) (_ : ENNReal.ofReal (r ^ 2) < T),
        ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
          ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
            ENNReal.ofReal (|heatExtension f y t| ^ 2 * t ^ α) := ennrpow_half_sq _

theorem le_heatCarlesonInitialSeminorm_sq {α : ℝ} {T : ℝ≥0∞} {f : E → ℝ} (x₀ : E) {r : ℝ}
    (hr : 0 < r) (hrT : ENNReal.ofReal (r ^ 2) < T) :
    ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
      ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
        ENNReal.ofReal (|heatExtension f y t| ^ 2 * t ^ α) ≤
      heatCarlesonInitialSeminorm α T f ^ 2 := by
  rw [heatCarlesonInitialSeminorm_sq]
  exact le_iSup₂_of_le x₀ r (le_iSup₂_of_le hr hrT le_rfl)

theorem heatCarlesonInitialSeminorm_sq_le_iff {α : ℝ} {T : ℝ≥0∞} {f : E → ℝ} {C : ℝ≥0∞} :
    heatCarlesonInitialSeminorm α T f ^ 2 ≤ C ↔
      ∀ (x₀ : E) (r : ℝ), 0 < r → ENNReal.ofReal (r ^ 2) < T →
        ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
          ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
            ENNReal.ofReal (|heatExtension f y t| ^ 2 * t ^ α) ≤ C := by
  simp only [heatCarlesonInitialSeminorm_sq, iSup_le_iff]

@[simp] theorem heatCarlesonInitialSeminorm_zero (α : ℝ) (T : ℝ≥0∞) :
    heatCarlesonInitialSeminorm α T (0 : E → ℝ) = 0 := by simp [heatCarlesonInitialSeminorm_def]

/-- Membership in the heat-Carleson initial-data space `((−Δ)^{α/2} ℒ_{2, n + 2α})_T^{-1}`. -/
def MemHeatCarlesonInitial (α : ℝ) (T : ℝ≥0∞) (f : E → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧ heatCarlesonInitialSeminorm α T f < ⊤

theorem memHeatCarlesonInitial_def (α : ℝ) (T : ℝ≥0∞) (f : E → ℝ) :
    MemHeatCarlesonInitial α T f =
      (AEStronglyMeasurable f volume ∧ heatCarlesonInitialSeminorm α T f < ⊤) := rfl

@[simp, grind =] theorem memHeatCarlesonInitial_iff {α : ℝ} {T : ℝ≥0∞} {f : E → ℝ} :
    MemHeatCarlesonInitial α T f ↔
      AEStronglyMeasurable f volume ∧ heatCarlesonInitialSeminorm α T f < ⊤ := Iff.rfl

theorem memHeatCarlesonInitial_zero (α : ℝ) (T : ℝ≥0∞) :
    MemHeatCarlesonInitial α T (0 : E → ℝ) := ⟨aestronglyMeasurable_zero, by simp⟩

/-- The **Kato solution seminorm** `‖u‖_{X_{n + 2α, T}}` for `T ∈ (0, ∞]`:
`sup_{x, 0 < t < T} √t |u(x, t)| +
 (sup_{x₀, 0 < r < √T} r^{-(2α + n)} ∫_0^{r²} ∫_{B(x₀, r)} |u(y, t)|² t^α dy dt)^{1/2}`. -/
def katoSolutionSeminorm (α : ℝ) (T : ℝ≥0∞) (u : E → ℝ → ℝ) : ℝ≥0∞ :=
  (⨆ (x : E) (t : ℝ) (_ : 0 < t) (_ : ENNReal.ofReal t < T),
      ENNReal.ofReal (Real.sqrt t * |u x t|)) +
    (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r) (_ : ENNReal.ofReal (r ^ 2) < T),
      ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
          ENNReal.ofReal (|u y t| ^ 2 * t ^ α)) ^ (1 / 2 : ℝ)

theorem katoSolutionSeminorm_def (α : ℝ) (T : ℝ≥0∞) (u : E → ℝ → ℝ) :
    katoSolutionSeminorm α T u =
      (⨆ (x : E) (t : ℝ) (_ : 0 < t) (_ : ENNReal.ofReal t < T),
          ENNReal.ofReal (Real.sqrt t * |u x t|)) +
        (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r) (_ : ENNReal.ofReal (r ^ 2) < T),
          ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
            ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
              ENNReal.ofReal (|u y t| ^ 2 * t ^ α)) ^ (1 / 2 : ℝ) := rfl

theorem le_katoSolutionSeminorm_sup {α : ℝ} {T : ℝ≥0∞} {u : E → ℝ → ℝ} (x : E) {t : ℝ}
    (ht : 0 < t) (htT : ENNReal.ofReal t < T) :
    ENNReal.ofReal (Real.sqrt t * |u x t|) ≤ katoSolutionSeminorm α T u := by
  refine le_trans ?_ le_self_add
  exact le_iSup₂_of_le x t (le_iSup₂_of_le ht htT le_rfl)

theorem le_katoSolutionSeminorm_carleson {α : ℝ} {T : ℝ≥0∞} {u : E → ℝ → ℝ} (x₀ : E) {r : ℝ}
    (hr : 0 < r) (hrT : ENNReal.ofReal (r ^ 2) < T) :
    (ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
      ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
        ENNReal.ofReal (|u y t| ^ 2 * t ^ α)) ^ (1 / 2 : ℝ) ≤ katoSolutionSeminorm α T u := by
  refine (ENNReal.rpow_le_rpow ?_ (by positivity)).trans le_add_self
  exact le_iSup₂_of_le x₀ r (le_iSup₂_of_le hr hrT le_rfl)

theorem katoSolutionSeminorm_le_add {α : ℝ} {T C₁ C₂ : ℝ≥0∞} {u : E → ℝ → ℝ}
    (h₁ : ∀ (x : E) (t : ℝ), 0 < t → ENNReal.ofReal t < T →
      ENNReal.ofReal (Real.sqrt t * |u x t|) ≤ C₁)
    (h₂ : ∀ (x₀ : E) (r : ℝ), 0 < r → ENNReal.ofReal (r ^ 2) < T →
      ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
          ENNReal.ofReal (|u y t| ^ 2 * t ^ α) ≤ C₂ ^ 2) :
    katoSolutionSeminorm α T u ≤ C₁ + C₂ := by
  refine add_le_add (by simpa only [iSup_le_iff] using h₁) ?_
  calc _ ≤ (C₂ ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (by simpa only [iSup_le_iff] using h₂) (by positivity)
    _ = C₂ := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem katoSolutionSeminorm_le_iff {α : ℝ} {T C : ℝ≥0∞} {u : E → ℝ → ℝ} :
    katoSolutionSeminorm α T u ≤ C ↔
      (⨆ (x : E) (t : ℝ) (_ : 0 < t) (_ : ENNReal.ofReal t < T),
          ENNReal.ofReal (Real.sqrt t * |u x t|)) +
        (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r) (_ : ENNReal.ofReal (r ^ 2) < T),
          ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
            ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
              ENNReal.ofReal (|u y t| ^ 2 * t ^ α)) ^ (1 / 2 : ℝ) ≤ C := Iff.rfl

@[simp] theorem katoSolutionSeminorm_zero (α : ℝ) (T : ℝ≥0∞) :
    katoSolutionSeminorm α T (0 : E → ℝ → ℝ) = 0 := by simp [katoSolutionSeminorm_def]

@[simp] theorem katoSolutionSeminorm_zero_horizon (α : ℝ) (u : E → ℝ → ℝ) :
    katoSolutionSeminorm α 0 u = 0 := by
  have h := katoSolutionSeminorm_le_add (α := α) (T := 0) (C₁ := 0) (C₂ := 0) (u := u)
    (fun _ _ _ ht0 ↦ (not_lt_zero ht0).elim) (fun _ _ _ hr0 ↦ (not_lt_zero hr0).elim)
  exact le_antisymm (by simpa using h) zero_le

@[simp] theorem heatCarlesonInitialSeminorm_zero_horizon (α : ℝ) (f : E → ℝ) :
    heatCarlesonInitialSeminorm α 0 f = 0 := by
  have h : heatCarlesonInitialSeminorm α 0 f ^ 2 ≤ 0 :=
    heatCarlesonInitialSeminorm_sq_le_iff.mpr fun _ _ _ hr0 ↦ (not_lt_zero hr0).elim
  exact eq_zero_of_pow_eq_zero (le_antisymm h zero_le)

/-- Membership in the Kato solution space `X_{n + 2α, T}(E × (0, ∞))`. -/
def MemKatoSolution (α : ℝ) (T : ℝ≥0∞) (u : E → ℝ → ℝ) : Prop := katoSolutionSeminorm α T u < ⊤

theorem memKatoSolution_def (α : ℝ) (T : ℝ≥0∞) (u : E → ℝ → ℝ) :
    MemKatoSolution α T u = (katoSolutionSeminorm α T u < ⊤) := rfl

@[simp, grind =] theorem memKatoSolution_iff {α : ℝ} {T : ℝ≥0∞} {u : E → ℝ → ℝ} :
    MemKatoSolution α T u ↔ katoSolutionSeminorm α T u < ⊤ := Iff.rfl

theorem memKatoSolution_zero (α : ℝ) (T : ℝ≥0∞) : MemKatoSolution α T (0 : E → ℝ → ℝ) := by simp

end CarlesonAndKato

/-! ### 4. Non-vacuity and non-tautology witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

private lemma not_lt_top_of_ge_sqrt {F : ℝ≥0∞}
    (h : ∀ t : ℝ, 1 ≤ t → ENNReal.ofReal (Real.sqrt t) ≤ F) : ¬ F < ⊤ := fun hlt ↦ by
  obtain ⟨N, hN⟩ := exists_nat_gt F.toReal
  have h1 := h ((N + 1 : ℝ) ^ 2) (by nlinarith)
  rw [Real.sqrt_sq (by positivity)] at h1
  linarith [(ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp h1]

private lemma harmonic_timeId :
    IsHarmonicOnUpperHalfSpace (fun (_ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦ t) := by
  let L : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] ℝ :=
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ
  have hfd : fderiv ℝ (toUpperHalfSpace (fun (_ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦ t)) =
      fun _ ↦ L := funext fun _ ↦ L.fderiv
  refine fun _ _ ↦ ⟨L.contDiff.contDiffAt, Filter.Eventually.of_forall fun _ ↦ ?_⟩
  simp only [Pi.zero_apply, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo, hfd,
    fderiv_const_apply]; simp

private lemma caloric_and_not_harmonic_quad_fin1 :
    let u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x t ↦ (x 0) ^ 2 + 2 * t
    IsCaloricOnUpperHalfSpace u ∧ ¬ IsHarmonicOnUpperHalfSpace u := by
  set p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  set jx := p0.comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)
  set jt := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ
  refine ⟨⟨((jx.contDiff.pow 2).add (contDiff_const.mul jt.contDiff)).contDiffOn,
      fun x {t} _ ↦ ?_⟩, fun h ↦ ?_⟩
  · have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2 + 2 * t) =
        fun y ↦ (2 * p0 y) • p0 := by
      ext y v; simpa [mul_assoc, p0] using congrArg (fun f ↦ f v)
        (((p0.hasFDerivAt (x := y)).pow 2).fun_add (hasFDerivAt_const (2 * t) y)).fderiv
    have hlap : (Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2 + 2 * t :
        EuclideanSpace ℝ (Fin 1) → ℝ)) x = 2 := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 1) ℝ)]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo, hfd,
        (((p0.hasFDerivAt (x := x)).const_mul 2).smul_const p0).fderiv]
      simp [p0, EuclideanSpace.basisFun_apply]
    rw [hlap]
    exact ((hasDerivAt_const t ((x 0) ^ 2)).fun_add ((hasDerivAt_id t).const_mul 2)).deriv.trans
      (by ring)
  · set z0 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) := WithLp.toLp 2 (0, (1 : ℝ))
    have hval := (h z0 (by simp [z0])).2.self_of_nhds
    have hfd : fderiv ℝ (toUpperHalfSpace
        (fun (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦ (x 0) ^ 2 + 2 * t)) =
        fun z ↦ (2 * jx z) • jx + (2 : ℝ) • jt := by
      change fderiv ℝ (fun z ↦ (jx z) ^ 2 + 2 * jt z) = _; ext z v
      simpa [mul_assoc] using congrArg (fun f ↦ f v)
        (((jx.hasFDerivAt (x := z)).pow 2).fun_add ((jt.hasFDerivAt (x := z)).const_mul 2)).fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ (toUpperHalfSpace
        (fun (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦ (x 0) ^ 2 + 2 * t))) z0 =
        ((2 : ℝ) • jx).smulRight jx := by
      rw [hfd]
      exact ((((jx.hasFDerivAt (x := z0)).const_mul 2).smul_const jx).add_const ((2 : ℝ) • jt))
        |>.fderiv
    set b := stdOrthonormalBasis ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
    have hsum : (∑ i, 2 * (jx (b i)) ^ 2) = 0 := by
      rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) z0] at hval
      refine (hval.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)).symm
      rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo, hfd2]
      simp [sq, mul_assoc]
    rw [← Finset.mul_sum, mul_eq_zero, or_iff_right two_ne_zero] at hsum
    have h0 : ∀ i, jx (b i) = 0 := fun i ↦ sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg
      fun j _ ↦ sq_nonneg (jx (b j))).mp hsum i (Finset.mem_univ i)
    let xhat : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) :=
      WithLp.toLp 2 (EuclideanSpace.single 0 (1 : ℝ), (0 : ℝ))
    have hzero : jx xhat = 0 := by
      rw [← b.sum_repr' xhat, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, h0 i, smul_zero]
    simp [jx, p0, xhat] at hzero

/-- Non-vacuity and non-tautology witnesses on `EuclideanSpace ℝ (Fin 1)` for
`IsHarmonicOnUpperHalfSpace`, `IsCaloricOnUpperHalfSpace`, `MemHarmonicBloch`, `MemCaloricBloch`,
`MemHomBesovNegOneInfty`, and `MemKatoSolution`. -/
theorem witnesses_upperHalfSpaceCarleson :
    (∃ u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ,
      IsHarmonicOnUpperHalfSpace u ∧ ¬ IsCaloricOnUpperHalfSpace u ∧ ¬ MemHarmonicBloch u) ∧
    (∃ u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ,
      IsCaloricOnUpperHalfSpace u ∧ ¬ IsHarmonicOnUpperHalfSpace u ∧ ¬ MemCaloricBloch u) ∧
    (∃ f : EuclideanSpace ℝ (Fin 1) → ℝ, MemHomBesovNegOneInfty f) ∧
    (∃ f : EuclideanSpace ℝ (Fin 1) → ℝ, ¬ MemHomBesovNegOneInfty f) ∧
    (∃ u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ, MemKatoSolution 0 ⊤ u) ∧
    (∃ u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ, ¬ MemKatoSolution 0 ⊤ u) := by
  refine ⟨⟨fun _ t ↦ t, harmonic_timeId, fun ⟨_, heq⟩ ↦ ?_, fun ⟨_, hlt⟩ ↦ ?_⟩,
    ⟨fun x t ↦ (x 0) ^ 2 + 2 * t, caloric_and_not_harmonic_quad_fin1.1,
      caloric_and_not_harmonic_quad_fin1.2, fun ⟨_, hlt⟩ ↦ ?_⟩,
    ⟨0, memHomBesovNegOneInfty_zero⟩, ⟨fun _ ↦ 1, fun ⟨_, hlt⟩ ↦ ?_⟩,
    ⟨0, memKatoSolution_zero 0 ⊤⟩, ⟨fun _ _ ↦ 1, fun hmem ↦ ?_⟩⟩
  · have h0 := heq (0 : EuclideanSpace ℝ (Fin 1)) one_pos; simp [laplacian_const] at h0
  · refine not_lt_top_of_ge_sqrt (F := harmonicBlochSeminorm (fun _ s ↦ s)) (fun t ht ↦ ?_) hlt
    have ht0 : 0 < t := by linarith
    have hcd : DifferentiableAt ℝ (toUpperHalfSpace (fun (_ : EuclideanSpace ℝ (Fin 1)) s ↦ s))
        (WithLp.toLp 2 (0, t)) := (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).differentiableAt
    have htot : totalGradNormSq (fun (_ : EuclideanSpace ℝ (Fin 1)) s ↦ s) 0 t = 1 := by
      rw [totalGradNormSq_eq_spatial_add_time hcd, spatialGradNormSq_def]; simp
    have hle := le_harmonicBlochSeminorm (u := fun (_ : EuclideanSpace ℝ (Fin 1)) s ↦ s) 0 ht0
    rw [htot, Real.sqrt_one, mul_one] at hle
    exact (ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨ht0.le, by nlinarith⟩)).trans hle
  · refine not_lt_top_of_ge_sqrt (F := caloricBlochSeminorm
      (fun (x : EuclideanSpace ℝ (Fin 1)) (s : ℝ) ↦ (x 0) ^ 2 + 2 * s)) (fun t ht ↦ ?_) hlt
    set l : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hl1 : ‖l‖ = 1 := le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
        simpa [l, Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le (p := 2) y 0)
      (by simpa [l] using l.le_opNorm (EuclideanSpace.single 0 (1 : ℝ)))
    have hfg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2 + 2 * t)
        ((2 : ℝ) • l) (EuclideanSpace.single 0 (1 : ℝ)) := by
      simpa [l] using ((l.hasFDerivAt (x := EuclideanSpace.single 0 (1 : ℝ))).pow 2).fun_add
        (hasFDerivAt_const (2 * t) _)
    have hsp : spatialGradNormSq
        (fun (x : EuclideanSpace ℝ (Fin 1)) (s : ℝ) ↦ (x 0) ^ 2 + 2 * s)
        (EuclideanSpace.single 0 (1 : ℝ)) t = 4 := by
      rw [spatialGradNormSq_def, hfg.fderiv, norm_smul, Real.norm_of_nonneg zero_le_two, hl1,
        mul_one]; norm_num
    have hle := le_caloricBlochSeminorm
      (u := fun (x : EuclideanSpace ℝ (Fin 1)) s ↦ (x 0) ^ 2 + 2 * s)
      (EuclideanSpace.single 0 (1 : ℝ)) (by linarith : (0 : ℝ) < t)
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [hsp, hsq4] at hle
    exact (ENNReal.ofReal_le_ofReal (by linarith [Real.sqrt_nonneg t])).trans hle
  · refine not_lt_top_of_ge_sqrt (F := homBesovNegOneInftySeminorm
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 1)) (fun t ht ↦ ?_) hlt
    have ht0 : 0 < t := by linarith
    have hle := le_homBesovNegOneInftySeminorm (f := fun _ : EuclideanSpace ℝ (Fin 1) ↦ 1) 0 ht0
    rwa [heatExtension_const ht0, abs_one, mul_one] at hle
  · refine not_lt_top_of_ge_sqrt (F := katoSolutionSeminorm 0 ⊤
      (fun (_ : EuclideanSpace ℝ (Fin 1)) _ ↦ 1)) (fun t ht ↦ ?_) (memKatoSolution_iff.mp hmem)
    simpa using le_katoSolutionSeminorm_sup (α := 0) (T := ⊤)
      (u := fun (_ : EuclideanSpace ℝ (Fin 1)) _ ↦ 1) 0 (by linarith) ENNReal.ofReal_lt_top

end Witnesses

end MeasureTheory
