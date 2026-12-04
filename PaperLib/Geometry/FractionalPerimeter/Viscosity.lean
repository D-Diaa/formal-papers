module

public import PaperLib.Geometry.FractionalPerimeter.BallCurvatureExt

/-!
# Non-Local Mean Curvature Viscosity Solutions

This module defines viscosity subsolutions, supersolutions, and solutions for the non-local
mean curvature operator `H_{K, E}` in `ℝ^d` and establishes their foundational API:

1. **Viscosity subsolutions, supersolutions, and solutions**:
   `MeasureTheory.IsNonlocalMeanCurvatureViscositySubsol`,
   `MeasureTheory.IsNonlocalMeanCurvatureViscositySupersol`, and
   `MeasureTheory.IsNonlocalMeanCurvatureViscositySol`, tested at boundary points
   `x ∈ frontier E ∩ Ω` admitting exterior (respectively interior) touching open balls
   `Metric.ball x₀ r` (`r > 0`).
2. **Projections, monotonicity, and complementation duality**: projection lemmas `.subsol` and
   `.supersol`, domain (`Ω₁ ⊆ Ω₂`) and constant (`C₁ ≤ C₂`) monotonicity, and complementation
   duality `E ↦ Eᶜ` negating the curvature bound (`C₀ ↦ -C₀`).
3. **Pointwise sufficiency and exterior-ball equivalence**: pointwise sufficiency from `H_{K, E}(x)`
   and, for measurable sets `E` and symmetric uniformly elliptic kernels `K` of order
   `s ∈ (0, 1)` (`d ≥ 1`), equivalence with `nonlocalMeanCurvatureK K E x ≤ C₀` at exterior
   touching-ball points via `MeasureTheory.hasNonlocalMeanCurvature_of_exterior_ball`.
4. **Boundary witnesses**: empty-frontier sets `Set.univ` and `∅` are viscosity solutions for any
   `K`, `Ω`, `C₀`, balls `Metric.ball x₀ r` (`r > 0`) are viscosity supersolutions for `C₀ = 0`,
   and small balls `Metric.ball 0 r` (`r > 0`) fail to be viscosity subsolutions for `C₀ = 0` (and
   for any `C₀` when `r` is sufficiently small).

## Main declarations

* `MeasureTheory.IsNonlocalMeanCurvatureViscositySubsol`,
  `MeasureTheory.IsNonlocalMeanCurvatureViscositySupersol`,
  `MeasureTheory.IsNonlocalMeanCurvatureViscositySol`
* `MeasureTheory.IsNonlocalMeanCurvatureViscositySol.subsol`,
  `MeasureTheory.IsNonlocalMeanCurvatureViscositySol.supersol`
* `MeasureTheory.IsNonlocalMeanCurvatureViscositySubsol.mono_set`,
  `MeasureTheory.IsNonlocalMeanCurvatureViscositySubsol.mono_const`,
  `MeasureTheory.IsNonlocalMeanCurvatureViscositySupersol.mono_set`,
  `MeasureTheory.IsNonlocalMeanCurvatureViscositySupersol.mono_const`,
  `MeasureTheory.IsNonlocalMeanCurvatureViscositySol.mono_set`
* `MeasureTheory.isNonlocalMeanCurvatureViscositySubsol_compl_iff`,
  `MeasureTheory.isNonlocalMeanCurvatureViscositySupersol_compl_iff`,
  `MeasureTheory.isNonlocalMeanCurvatureViscositySol_compl_iff`,
  `MeasureTheory.IsNonlocalMeanCurvatureViscositySol.subsol_compl_zero`
* `MeasureTheory.isNonlocalMeanCurvatureViscositySubsol_of_forall_hasNonlocalMeanCurvature`,
  `MeasureTheory.isNonlocalMeanCurvatureViscositySubsol_of_forall_eq_zero`,
  `MeasureTheory.isNonlocalMeanCurvatureViscositySubsol_iff_nonlocalMeanCurvatureK_le`,
  `MeasureTheory.isNonlocalMeanCurvatureViscositySupersol_iff_le_nonlocalMeanCurvatureK`
* `MeasureTheory.isNonlocalMeanCurvatureViscositySol_univ`,
  `MeasureTheory.isNonlocalMeanCurvatureViscositySol_empty`,
  `MeasureTheory.isNonlocalMeanCurvatureViscositySupersol_ball_zero`,
  `MeasureTheory.not_isNonlocalMeanCurvatureViscositySubsol_ball_zero`
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Set TopologicalSpace

section Definitions

/-- A set `E ⊆ ℝ^d` is a viscosity subsolution of `H_{K, E} ≤ C₀` in `Ω` if at every boundary point
`x ∈ frontier E ∩ Ω` touched from the exterior by an open ball `Metric.ball x₀ r ⊆ Eᶜ` (`r > 0`)
with `x ∈ frontier (Metric.ball x₀ r)`, the principal-value non-local mean curvature `H_{K, E}(x)`
exists in `EReal` and satisfies `H_{K, E}(x) ≤ C₀`. -/
def IsNonlocalMeanCurvatureViscositySubsol {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (E Ω : Set (EuclideanSpace ℝ (Fin d))) (C₀ : ℝ) : Prop :=
  ∀ x ∈ frontier E ∩ Ω,
    (∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ r > 0,
      Metric.ball x₀ r ⊆ Eᶜ ∧ x ∈ frontier (Metric.ball x₀ r)) →
    ∃ H : EReal, HasNonlocalMeanCurvature K E x H ∧ H ≤ (C₀ : EReal)

/-- Definitional unfolding of `IsNonlocalMeanCurvatureViscositySubsol`. -/
theorem isNonlocalMeanCurvatureViscositySubsol_def {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (E Ω : Set (EuclideanSpace ℝ (Fin d))) (C₀ : ℝ) :
    IsNonlocalMeanCurvatureViscositySubsol K E Ω C₀ ↔
      ∀ x ∈ frontier E ∩ Ω,
        (∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ r > 0,
          Metric.ball x₀ r ⊆ Eᶜ ∧ x ∈ frontier (Metric.ball x₀ r)) →
        ∃ H : EReal, HasNonlocalMeanCurvature K E x H ∧ H ≤ (C₀ : EReal) :=
  Iff.rfl

/-- Characterization of `IsNonlocalMeanCurvatureViscositySubsol` for `grind`. -/
@[grind =]
theorem isNonlocalMeanCurvatureViscositySubsol_iff {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω : Set (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ} :
    IsNonlocalMeanCurvatureViscositySubsol K E Ω C₀ ↔
      ∀ x ∈ frontier E ∩ Ω,
        (∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ r > 0,
          Metric.ball x₀ r ⊆ Eᶜ ∧ x ∈ frontier (Metric.ball x₀ r)) →
        ∃ H : EReal, HasNonlocalMeanCurvature K E x H ∧ H ≤ (C₀ : EReal) :=
  Iff.rfl

/-- A set `E ⊆ ℝ^d` is a viscosity supersolution of `H_{K, E} ≥ C₀` in `Ω` if at every boundary
point `x ∈ frontier E ∩ Ω` touched from the interior by an open ball `Metric.ball x₀ r ⊆ E`
(`r > 0`) with `x ∈ frontier (Metric.ball x₀ r)`, the principal-value non-local mean curvature
`H_{K, E}(x)` exists in `EReal` and satisfies `C₀ ≤ H_{K, E}(x)`. -/
def IsNonlocalMeanCurvatureViscositySupersol {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (E Ω : Set (EuclideanSpace ℝ (Fin d))) (C₀ : ℝ) : Prop :=
  ∀ x ∈ frontier E ∩ Ω,
    (∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ r > 0,
      Metric.ball x₀ r ⊆ E ∧ x ∈ frontier (Metric.ball x₀ r)) →
    ∃ H : EReal, HasNonlocalMeanCurvature K E x H ∧ (C₀ : EReal) ≤ H

/-- Definitional unfolding of `IsNonlocalMeanCurvatureViscositySupersol`. -/
theorem isNonlocalMeanCurvatureViscositySupersol_def {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (E Ω : Set (EuclideanSpace ℝ (Fin d))) (C₀ : ℝ) :
    IsNonlocalMeanCurvatureViscositySupersol K E Ω C₀ ↔
      ∀ x ∈ frontier E ∩ Ω,
        (∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ r > 0,
          Metric.ball x₀ r ⊆ E ∧ x ∈ frontier (Metric.ball x₀ r)) →
        ∃ H : EReal, HasNonlocalMeanCurvature K E x H ∧ (C₀ : EReal) ≤ H :=
  Iff.rfl

/-- Characterization of `IsNonlocalMeanCurvatureViscositySupersol` for `grind`. -/
@[grind =]
theorem isNonlocalMeanCurvatureViscositySupersol_iff {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω : Set (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ} :
    IsNonlocalMeanCurvatureViscositySupersol K E Ω C₀ ↔
      ∀ x ∈ frontier E ∩ Ω,
        (∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ r > 0,
          Metric.ball x₀ r ⊆ E ∧ x ∈ frontier (Metric.ball x₀ r)) →
        ∃ H : EReal, HasNonlocalMeanCurvature K E x H ∧ (C₀ : EReal) ≤ H :=
  Iff.rfl

/-- A set `E ⊆ ℝ^d` is a viscosity solution of `H_{K, E} = C₀` in `Ω` if it is both a viscosity
subsolution and a viscosity supersolution of `H_{K, E} = C₀` in `Ω`. -/
def IsNonlocalMeanCurvatureViscositySol {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (E Ω : Set (EuclideanSpace ℝ (Fin d))) (C₀ : ℝ) : Prop :=
  IsNonlocalMeanCurvatureViscositySubsol K E Ω C₀ ∧
    IsNonlocalMeanCurvatureViscositySupersol K E Ω C₀

/-- Definitional unfolding of `IsNonlocalMeanCurvatureViscositySol`. -/
theorem isNonlocalMeanCurvatureViscositySol_def {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (E Ω : Set (EuclideanSpace ℝ (Fin d))) (C₀ : ℝ) :
    IsNonlocalMeanCurvatureViscositySol K E Ω C₀ ↔
      IsNonlocalMeanCurvatureViscositySubsol K E Ω C₀ ∧
        IsNonlocalMeanCurvatureViscositySupersol K E Ω C₀ :=
  Iff.rfl

/-- Characterization of `IsNonlocalMeanCurvatureViscositySol` for `grind`. -/
@[grind =]
theorem isNonlocalMeanCurvatureViscositySol_iff {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω : Set (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ} :
    IsNonlocalMeanCurvatureViscositySol K E Ω C₀ ↔
      IsNonlocalMeanCurvatureViscositySubsol K E Ω C₀ ∧
        IsNonlocalMeanCurvatureViscositySupersol K E Ω C₀ :=
  Iff.rfl

end Definitions

section BasicProperties

/-- Every viscosity solution is a viscosity subsolution. -/
theorem IsNonlocalMeanCurvatureViscositySol.subsol {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω : Set (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ}
    (h : IsNonlocalMeanCurvatureViscositySol K E Ω C₀) :
    IsNonlocalMeanCurvatureViscositySubsol K E Ω C₀ :=
  h.1

/-- Every viscosity solution is a viscosity supersolution. -/
theorem IsNonlocalMeanCurvatureViscositySol.supersol {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω : Set (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ}
    (h : IsNonlocalMeanCurvatureViscositySol K E Ω C₀) :
    IsNonlocalMeanCurvatureViscositySupersol K E Ω C₀ :=
  h.2

/-- Domain monotonicity for viscosity subsolutions: restricting from `Ω₂` to `Ω₁ ⊆ Ω₂` preserves
`IsNonlocalMeanCurvatureViscositySubsol`. -/
theorem IsNonlocalMeanCurvatureViscositySubsol.mono_set {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ}
    (h : IsNonlocalMeanCurvatureViscositySubsol K E Ω₂ C₀) (hΩ : Ω₁ ⊆ Ω₂) :
    IsNonlocalMeanCurvatureViscositySubsol K E Ω₁ C₀ :=
  fun x hx hball ↦ h x ⟨hx.1, hΩ hx.2⟩ hball

/-- Constant monotonicity for viscosity subsolutions: increasing `C₁` to `C₂ ≥ C₁` preserves
`IsNonlocalMeanCurvatureViscositySubsol`. -/
theorem IsNonlocalMeanCurvatureViscositySubsol.mono_const {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω : Set (EuclideanSpace ℝ (Fin d))} {C₁ C₂ : ℝ}
    (h : IsNonlocalMeanCurvatureViscositySubsol K E Ω C₁) (hC : C₁ ≤ C₂) :
    IsNonlocalMeanCurvatureViscositySubsol K E Ω C₂ := by
  intro x hx hball
  obtain ⟨H, hH, hle⟩ := h x hx hball
  exact ⟨H, hH, hle.trans (EReal.coe_le_coe_iff.mpr hC)⟩

/-- Domain monotonicity for viscosity supersolutions: restricting from `Ω₂` to `Ω₁ ⊆ Ω₂` preserves
`IsNonlocalMeanCurvatureViscositySupersol`. -/
theorem IsNonlocalMeanCurvatureViscositySupersol.mono_set {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ}
    (h : IsNonlocalMeanCurvatureViscositySupersol K E Ω₂ C₀) (hΩ : Ω₁ ⊆ Ω₂) :
    IsNonlocalMeanCurvatureViscositySupersol K E Ω₁ C₀ :=
  fun x hx hball ↦ h x ⟨hx.1, hΩ hx.2⟩ hball

/-- Constant monotonicity for viscosity supersolutions: decreasing `C₂` to `C₁ ≤ C₂` preserves
`IsNonlocalMeanCurvatureViscositySupersol`. -/
theorem IsNonlocalMeanCurvatureViscositySupersol.mono_const {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω : Set (EuclideanSpace ℝ (Fin d))} {C₁ C₂ : ℝ}
    (h : IsNonlocalMeanCurvatureViscositySupersol K E Ω C₂) (hC : C₁ ≤ C₂) :
    IsNonlocalMeanCurvatureViscositySupersol K E Ω C₁ := by
  intro x hx hball
  obtain ⟨H, hH, hle⟩ := h x hx hball
  exact ⟨H, hH, (EReal.coe_le_coe_iff.mpr hC).trans hle⟩

/-- Domain monotonicity for viscosity solutions: restricting from `Ω₂` to `Ω₁ ⊆ Ω₂` preserves
`IsNonlocalMeanCurvatureViscositySol`. -/
theorem IsNonlocalMeanCurvatureViscositySol.mono_set {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ}
    (h : IsNonlocalMeanCurvatureViscositySol K E Ω₂ C₀) (hΩ : Ω₁ ⊆ Ω₂) :
    IsNonlocalMeanCurvatureViscositySol K E Ω₁ C₀ :=
  ⟨h.1.mono_set hΩ, h.2.mono_set hΩ⟩

/-- Complementation duality: `Eᶜ` is a viscosity subsolution with bound `C₀` if and only if `E`
is a viscosity supersolution with bound `-C₀`. -/
@[simp]
theorem isNonlocalMeanCurvatureViscositySubsol_compl_iff {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω : Set (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ} :
    IsNonlocalMeanCurvatureViscositySubsol K Eᶜ Ω C₀ ↔
      IsNonlocalMeanCurvatureViscositySupersol K E Ω (-C₀) := by
  constructor
  · intro hsub x hx ⟨x₀, r, hr, hball, hx_front⟩
    have hx' : x ∈ frontier Eᶜ ∩ Ω := ⟨(frontier_compl E).symm ▸ hx.1, hx.2⟩
    have hball' : Metric.ball x₀ r ⊆ Eᶜᶜ := (compl_compl E).symm ▸ hball
    obtain ⟨H, hH, hle⟩ := hsub x hx' ⟨x₀, r, hr, hball', hx_front⟩
    refine ⟨-H, hasNonlocalMeanCurvature_compl_iff.mp (by simpa using hH), ?_⟩
    rw [EReal.coe_neg]
    exact EReal.neg_le_neg_iff.mpr hle
  · intro hsup x hx ⟨x₀, r, hr, hball, hx_front⟩
    have hx' : x ∈ frontier E ∩ Ω := ⟨frontier_compl E ▸ hx.1, hx.2⟩
    have hball' : Metric.ball x₀ r ⊆ E := compl_compl E ▸ hball
    obtain ⟨H, hH, hle⟩ := hsup x hx' ⟨x₀, r, hr, hball', hx_front⟩
    refine ⟨-H, hasNonlocalMeanCurvature_compl_iff.mpr hH, ?_⟩
    rw [EReal.coe_neg] at hle
    simpa using EReal.neg_le_neg_iff.mpr hle

/-- Complementation duality: `Eᶜ` is a viscosity supersolution with bound `C₀` if and only if `E`
is a viscosity subsolution with bound `-C₀`. -/
@[simp]
theorem isNonlocalMeanCurvatureViscositySupersol_compl_iff {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω : Set (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ} :
    IsNonlocalMeanCurvatureViscositySupersol K Eᶜ Ω C₀ ↔
      IsNonlocalMeanCurvatureViscositySubsol K E Ω (-C₀) := by
  simpa using (isNonlocalMeanCurvatureViscositySubsol_compl_iff (K := K) (E := Eᶜ) (Ω := Ω)
    (C₀ := -C₀)).symm

/-- Complementation duality: `Eᶜ` is a viscosity solution with bound `C₀` if and only if `E` is
a viscosity solution with bound `-C₀`. -/
@[simp]
theorem isNonlocalMeanCurvatureViscositySol_compl_iff {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω : Set (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ} :
    IsNonlocalMeanCurvatureViscositySol K Eᶜ Ω C₀ ↔
      IsNonlocalMeanCurvatureViscositySol K E Ω (-C₀) := by
  simp only [isNonlocalMeanCurvatureViscositySol_def,
    isNonlocalMeanCurvatureViscositySubsol_compl_iff,
    isNonlocalMeanCurvatureViscositySupersol_compl_iff, and_comm]

/-- A zero-mean-curvature viscosity solution `E` has complement `Eᶜ` also a zero-mean-curvature
viscosity subsolution. -/
theorem IsNonlocalMeanCurvatureViscositySol.subsol_compl_zero {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsNonlocalMeanCurvatureViscositySol K E Ω 0) :
    IsNonlocalMeanCurvatureViscositySubsol K Eᶜ Ω 0 :=
  isNonlocalMeanCurvatureViscositySubsol_compl_iff.mpr (by simpa using h.supersol)

end BasicProperties

section PointwiseAndExteriorBall

/-- Pointwise existence of principal-value non-local mean curvature bounded above by `C₀` on
`frontier E ∩ Ω` implies `IsNonlocalMeanCurvatureViscositySubsol K E Ω C₀`. -/
theorem isNonlocalMeanCurvatureViscositySubsol_of_forall_hasNonlocalMeanCurvature {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω : Set (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ}
    (h : ∀ x ∈ frontier E ∩ Ω,
      ∃ H : EReal, HasNonlocalMeanCurvature K E x H ∧ H ≤ (C₀ : EReal)) :
    IsNonlocalMeanCurvatureViscositySubsol K E Ω C₀ :=
  fun x hx _hball ↦ h x hx

/-- Pointwise vanishing of principal-value non-local mean curvature on `frontier E ∩ Ω` implies
`IsNonlocalMeanCurvatureViscositySubsol K E Ω 0`. -/
theorem isNonlocalMeanCurvatureViscositySubsol_of_forall_eq_zero {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : ∀ x ∈ frontier E ∩ Ω, HasNonlocalMeanCurvature K E x 0) :
    IsNonlocalMeanCurvatureViscositySubsol K E Ω 0 :=
  isNonlocalMeanCurvatureViscositySubsol_of_forall_hasNonlocalMeanCurvature
    fun x hx ↦ ⟨0, h x hx, by simp⟩

/-- Pointwise existence of principal-value non-local mean curvature bounded below by `C₀` on
`frontier E ∩ Ω` implies `IsNonlocalMeanCurvatureViscositySupersol K E Ω C₀`. -/
theorem isNonlocalMeanCurvatureViscositySupersol_of_forall_hasNonlocalMeanCurvature {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω : Set (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ}
    (h : ∀ x ∈ frontier E ∩ Ω,
      ∃ H : EReal, HasNonlocalMeanCurvature K E x H ∧ (C₀ : EReal) ≤ H) :
    IsNonlocalMeanCurvatureViscositySupersol K E Ω C₀ :=
  fun x hx _hball ↦ h x hx

/-- Pointwise vanishing of principal-value non-local mean curvature on `frontier E ∩ Ω` implies
`IsNonlocalMeanCurvatureViscositySupersol K E Ω 0`. -/
theorem isNonlocalMeanCurvatureViscositySupersol_of_forall_eq_zero {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : ∀ x ∈ frontier E ∩ Ω, HasNonlocalMeanCurvature K E x 0) :
    IsNonlocalMeanCurvatureViscositySupersol K E Ω 0 :=
  isNonlocalMeanCurvatureViscositySupersol_of_forall_hasNonlocalMeanCurvature
    fun x hx ↦ ⟨0, h x hx, by simp⟩

/-- For a measurable set `E ⊆ ℝ^d` (`d ≥ 1`) and a symmetric uniformly elliptic kernel `K` of
order `s ∈ (0, 1)`, `E` is a viscosity subsolution of `H_{K, E} ≤ C₀` in `Ω` if and only if
`nonlocalMeanCurvatureK K E x ≤ C₀` at every `x ∈ frontier E ∩ Ω` admitting an exterior touching
open ball. -/
theorem isNonlocalMeanCurvatureViscositySubsol_iff_nonlocalMeanCurvatureK_le {d : ℕ}
    (hd : 1 ≤ d) {s lam Lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsEllipticFractionalKernel d s lam Lam K)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ} :
    IsNonlocalMeanCurvatureViscositySubsol K E Ω C₀ ↔
      ∀ x ∈ frontier E ∩ Ω,
        (∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ r > 0,
          Metric.ball x₀ r ⊆ Eᶜ ∧ x ∈ frontier (Metric.ball x₀ r)) →
        nonlocalMeanCurvatureK K E x ≤ (C₀ : EReal) := by
  constructor
  · intro hsub x hx hball
    obtain ⟨H, hH, hle⟩ := hsub x hx hball
    exact hH.nonlocalMeanCurvatureK_eq ▸ hle
  · intro hle x hx ⟨x₀, r, hr, hsub, hx_front⟩
    have hdisj : Disjoint E (Metric.ball x₀ r) :=
      Set.disjoint_left.2 fun y hyE hyB ↦ hsub hyB hyE
    obtain ⟨H_B, -, hH⟩ :=
      hasNonlocalMeanCurvature_of_exterior_ball hd hs0 hs1 hK hE x₀ hr hdisj hx_front
    exact ⟨_, hH, hH.nonlocalMeanCurvatureK_eq ▸ hle x hx ⟨x₀, r, hr, hsub, hx_front⟩⟩

private theorem hasNonlocalMeanCurvature_of_compl {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {H : EReal}
    (h : HasNonlocalMeanCurvature K Eᶜ x H) :
    HasNonlocalMeanCurvature K E x (-H) :=
  hasNonlocalMeanCurvature_compl_iff.mp (by simpa only [neg_neg] using h)

/-- For a measurable set `E ⊆ ℝ^d` (`d ≥ 1`) and a symmetric uniformly elliptic kernel `K` of
order `s ∈ (0, 1)`, `E` is a viscosity supersolution of `H_{K, E} ≥ C₀` in `Ω` if and only if
`C₀ ≤ nonlocalMeanCurvatureK K E x` at every `x ∈ frontier E ∩ Ω` admitting an interior touching
open ball. -/
theorem isNonlocalMeanCurvatureViscositySupersol_iff_le_nonlocalMeanCurvatureK {d : ℕ}
    (hd : 1 ≤ d) {s lam Lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsEllipticFractionalKernel d s lam Lam K)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ} :
    IsNonlocalMeanCurvatureViscositySupersol K E Ω C₀ ↔
      ∀ x ∈ frontier E ∩ Ω,
        (∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ r > 0,
          Metric.ball x₀ r ⊆ E ∧ x ∈ frontier (Metric.ball x₀ r)) →
        (C₀ : EReal) ≤ nonlocalMeanCurvatureK K E x := by
  constructor
  · intro hsup x hx hball
    obtain ⟨H, hH, hle⟩ := hsup x hx hball
    exact hH.nonlocalMeanCurvatureK_eq ▸ hle
  · intro hle x hx ⟨x₀, r, hr, hsub, hx_front⟩
    have hdisj : Disjoint Eᶜ (Metric.ball x₀ r) :=
      Set.disjoint_left.2 fun y hyEc hyB ↦ hyEc (hsub hyB)
    obtain ⟨H_B, -, hHc⟩ :=
      hasNonlocalMeanCurvature_of_exterior_ball hd hs0 hs1 hK hE.compl x₀ hr hdisj hx_front
    have hH := hasNonlocalMeanCurvature_of_compl hHc
    exact ⟨_, hH, hH.nonlocalMeanCurvatureK_eq ▸ hle x hx ⟨x₀, r, hr, hsub, hx_front⟩⟩

end PointwiseAndExteriorBall

section Witnesses

/-- The whole space `Set.univ` has empty frontier and is therefore a viscosity solution of
`H_{K, Set.univ} = C₀` in any `Ω` for any kernel `K` and constant `C₀`. -/
theorem isNonlocalMeanCurvatureViscositySol_univ {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (C₀ : ℝ) :
    IsNonlocalMeanCurvatureViscositySol K Set.univ Ω C₀ := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> simp at hx

/-- The empty set `∅` has empty frontier and is therefore a viscosity solution of `H_{K, ∅} = C₀`
in any `Ω` for any kernel `K` and constant `C₀`. -/
theorem isNonlocalMeanCurvatureViscositySol_empty {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (C₀ : ℝ) :
    IsNonlocalMeanCurvatureViscositySol K ∅ Ω C₀ := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> simp at hx

/-- For `d ≥ 1`, `s ∈ (0, 1)`, and a symmetric uniformly elliptic kernel `K`, any open ball
`Metric.ball x₀ r` (`r > 0`) is a viscosity supersolution of `H_{K, E} ≥ 0` in any `Ω`. -/
theorem isNonlocalMeanCurvatureViscositySupersol_ball_zero {d : ℕ} (hd : 1 ≤ d)
    {s lam Lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsEllipticFractionalKernel d s lam Lam K)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsNonlocalMeanCurvatureViscositySupersol K (Metric.ball x₀ r) Ω 0 := by
  intro x hx _hball
  obtain ⟨H, hH, hlo, _⟩ := hasNonlocalMeanCurvature_ball_bounds hd hs0 hs1 hK x₀ hr hx.1
  have hpos : 0 < H := lt_of_lt_of_le
    (mul_pos (mul_pos hK.lam_pos (Real.rpow_pos_of_pos hr (-s)))
      (unitBallRieszMeanCurvature_pos hd hs0 hs1)) hlo
  exact ⟨(H : EReal), hH, EReal.coe_nonneg.mpr hpos.le⟩

/-- For `d ≥ 1`, `s ∈ (0, 1)`, and a symmetric uniformly elliptic kernel `K`, an open ball
`Metric.ball 0 r` (`r > 0`) fails to be a viscosity subsolution of `H_{K, E} ≤ C₀` in `Set.univ`
whenever `C₀ < lam * r ^ (-s) * unitBallRieszMeanCurvature d s`. -/
theorem not_isNonlocalMeanCurvatureViscositySubsol_ball_of_lt {d : ℕ} (hd : 1 ≤ d)
    {s lam Lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsEllipticFractionalKernel d s lam Lam K) {r C₀ : ℝ} (hr : 0 < r)
    (hC₀ : C₀ < lam * r ^ (-s) * unitBallRieszMeanCurvature d s) :
    ¬ IsNonlocalMeanCurvatureViscositySubsol K (Metric.ball 0 r) Set.univ C₀ := by
  intro hsub
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x : EuclideanSpace ℝ (Fin d) := r • e₀
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, he₀, Real.norm_of_nonneg hr.le, mul_one]
  have hx_front : x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin d)) hr.ne', mem_sphere_zero_iff_norm]
    exact hx_norm
  let x₀ : EuclideanSpace ℝ (Fin d) := (2 * r) • e₀
  have hball_sub : Metric.ball x₀ r ⊆ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ := by
    intro y hy
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    rw [mem_ball, dist_eq_norm] at hy
    have hx₀_norm : ‖x₀‖ = 2 * r := by
      rw [norm_smul, he₀, Real.norm_of_nonneg (by positivity), mul_one]
    have htri : ‖x₀‖ ≤ ‖x₀ - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x₀ - y) y
    rw [norm_sub_rev] at htri
    linarith
  have hx_front_ext : x ∈ frontier (Metric.ball x₀ r) := by
    rw [frontier_ball x₀ hr.ne', mem_sphere_iff_norm]
    have hdiff : x - x₀ = (-r) • e₀ := by
      dsimp only [x, x₀]
      rw [← sub_smul]
      congr 1
      ring
    rw [hdiff, norm_smul, he₀, norm_neg, Real.norm_of_nonneg hr.le, mul_one]
  obtain ⟨H, hH, hle⟩ :=
    hsub x ⟨hx_front, Set.mem_univ x⟩ ⟨x₀, r, hr, hball_sub, hx_front_ext⟩
  obtain ⟨H_real, hH_real, hlo, _⟩ :=
    hasNonlocalMeanCurvature_ball_bounds hd hs0 hs1 hK 0 hr hx_front
  have hEq : H = (H_real : EReal) := hH.unique hH_real
  rw [hEq, EReal.coe_le_coe_iff] at hle
  linarith

/-- For `d ≥ 1`, `s ∈ (0, 1)`, and a symmetric uniformly elliptic kernel `K`, any open ball
`Metric.ball 0 r` (`r > 0`) fails to be a viscosity subsolution of `H_{K, E} ≤ 0` in
`Set.univ`. -/
theorem not_isNonlocalMeanCurvatureViscositySubsol_ball_zero {d : ℕ} (hd : 1 ≤ d)
    {s lam Lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsEllipticFractionalKernel d s lam Lam K) {r : ℝ} (hr : 0 < r) :
    ¬ IsNonlocalMeanCurvatureViscositySubsol K (Metric.ball 0 r) Set.univ 0 := by
  have hpos : 0 < lam * r ^ (-s) * unitBallRieszMeanCurvature d s :=
    mul_pos (mul_pos hK.lam_pos (Real.rpow_pos_of_pos hr (-s)))
      (unitBallRieszMeanCurvature_pos hd hs0 hs1)
  exact not_isNonlocalMeanCurvatureViscositySubsol_ball_of_lt hd hs0 hs1 hK hr hpos

/-- For `d ≥ 1`, `s ∈ (0, 1)`, a symmetric uniformly elliptic kernel `K`, and any constant
`C₀ : ℝ`, a sufficiently small ball `Metric.ball 0 r` (`r > 0`) fails to be a viscosity
subsolution of `H_{K, E} ≤ C₀` in `Set.univ`. -/
theorem exists_not_isNonlocalMeanCurvatureViscositySubsol_ball {d : ℕ} (hd : 1 ≤ d)
    {s lam Lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsEllipticFractionalKernel d s lam Lam K) (C₀ : ℝ) :
    ∃ r > 0, ¬ IsNonlocalMeanCurvatureViscositySubsol K (Metric.ball 0 r) Set.univ C₀ := by
  let c : ℝ := lam * unitBallRieszMeanCurvature d s
  have hc : 0 < c := mul_pos hK.lam_pos (unitBallRieszMeanCurvature_pos hd hs0 hs1)
  rcases le_or_gt C₀ 0 with hC₀ | hC₀
  · refine ⟨1, zero_lt_one, not_isNonlocalMeanCurvatureViscositySubsol_ball_of_lt hd hs0 hs1 hK
      zero_lt_one ?_⟩
    simpa [c] using lt_of_le_of_lt hC₀ hc
  · let r : ℝ := (c / (2 * C₀)) ^ (1 / s)
    have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hc (by positivity)) _
    refine ⟨r, hr, not_isNonlocalMeanCurvatureViscositySubsol_ball_of_lt hd hs0 hs1 hK hr ?_⟩
    have hr_neg : r ^ (-s) = 2 * C₀ / c := by
      dsimp only [r]
      rw [← Real.rpow_mul (div_pos hc (by positivity)).le]
      have hexp : (1 / s) * (-s) = -1 := by
        field_simp [hs0.ne']
      rw [hexp, Real.rpow_neg_one, inv_div]
    have hval : lam * r ^ (-s) * unitBallRieszMeanCurvature d s = 2 * C₀ := by
      calc
        lam * r ^ (-s) * unitBallRieszMeanCurvature d s
            = c * r ^ (-s) := by dsimp only [c]; ring
        _ = c * (2 * C₀ / c) := by rw [hr_neg]
        _ = 2 * C₀ := mul_div_cancel₀ _ hc.ne'
    linarith

/-- For `d ≥ 1`, `s ∈ (0, 1)`, and a symmetric uniformly elliptic kernel `K`, the complement of an
open ball `(Metric.ball 0 r)ᶜ` (`r > 0`) fails to be a viscosity supersolution of `H_{K, E} ≥ 0`
in `Set.univ`. -/
theorem not_isNonlocalMeanCurvatureViscositySupersol_compl_ball_zero {d : ℕ} (hd : 1 ≤ d)
    {s lam Lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsEllipticFractionalKernel d s lam Lam K) {r : ℝ} (hr : 0 < r) :
    ¬ IsNonlocalMeanCurvatureViscositySupersol K (Metric.ball 0 r)ᶜ Set.univ 0 := by
  rw [isNonlocalMeanCurvatureViscositySupersol_compl_iff, neg_zero]
  exact not_isNonlocalMeanCurvatureViscositySubsol_ball_zero hd hs0 hs1 hK hr

end Witnesses

end MeasureTheory
