module

public import PaperLib.Statistics.Classification.SurrogateLoss
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Relative-Margin, PERM Two-Stage, and Smoothed Multiclass Surrogate Losses

Reusable theory of multiclass relative-margin-based surrogate losses, permutation-equivariant
relative-margin-based (PERM) two-stage surrogates, and kernel-smoothed and product-smoothed
multiclass surrogate losses built on `PaperLib.Statistics.Classification.SurrogateLoss`.

## Main definitions

* `Statistics.Classification.relDiffFirst`, `embedRelScore`: relative-margin coordinate
  differences `j ↦ x 0 - x j.succ` and canonical right-inverse embedding `g ↦ (0, -g)`.
* `Statistics.Classification.HasRelativeMarginTemplate`, `IsRelativeMarginSurrogate`:
  characterization of relative-margin-based multiclass surrogates via shift invariance.
* `Statistics.Classification.pairDiffDrop`, `IsTwoStagePermSymmetric`,
  `HasTwoStagePermTemplate`, `IsTwoStagePermSurrogate`: pairwise margin drops and
  permutation-equivariant relative-margin-based two-stage surrogates.
* `Statistics.Classification.cdfOfDensity`, `kernelSurrogate`, `productSurrogate`,
  `productSurrogateTemplate`: cumulative distribution functions of densities, kernel-smoothed
  multiclass surrogates, and product-based smoothed surrogates with explicit relative-margin
  templates.
-/

public section

namespace Statistics.Classification

open scoped BigOperators

/-! ### Relative-margin coordinate differences and canonical embedding -/

/-- The relative-margin coordinate difference vector `j ↦ x 0 - x j.succ` on `Fin (k + 1) → ℝ`. -/
def relDiffFirst {k : ℕ} (x : Fin (k + 1) → ℝ) : Fin k → ℝ :=
  fun j ↦ x 0 - x j.succ

/-- Definitional expansion of `relDiffFirst`. -/
theorem relDiffFirst_def {k : ℕ} :
    relDiffFirst (k := k) = fun x j ↦ x 0 - x j.succ := by rfl

/-- Evaluation of `relDiffFirst` at `x` and `j`. -/
@[simp, grind =] theorem relDiffFirst_apply {k : ℕ} (x : Fin (k + 1) → ℝ) (j : Fin k) :
    relDiffFirst x j = x 0 - x j.succ := by rfl

/-- Shifting every coordinate of `x` by a constant preserves `relDiffFirst x`. -/
theorem relDiffFirst_add_const {k : ℕ} (x : Fin (k + 1) → ℝ) (c : ℝ) :
    relDiffFirst (fun i ↦ x i + c) = relDiffFirst x := by
  ext j
  simp only [relDiffFirst_apply]
  ring

/-- `relDiffFirst` is homogeneous with respect to scalar multiplication. -/
theorem relDiffFirst_smul {k : ℕ} (c : ℝ) (x : Fin (k + 1) → ℝ) :
    relDiffFirst (c • x) = c • relDiffFirst x := by
  ext j
  simp only [relDiffFirst_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `relDiffFirst` is continuous on `Fin (k + 1) → ℝ`. -/
theorem continuous_relDiffFirst {k : ℕ} : Continuous (relDiffFirst (k := k)) := by
  rw [relDiffFirst_def]
  exact continuous_pi fun j ↦ (continuous_apply (0 : Fin (k + 1))).sub (continuous_apply j.succ)

/-- `relDiffFirst` is Borel measurable on `Fin (k + 1) → ℝ`. -/
theorem measurable_relDiffFirst {k : ℕ} : Measurable (relDiffFirst (k := k)) :=
  continuous_relDiffFirst.measurable

/-- Canonical embedding `g ↦ (0, -g)` from relative-margin vectors `Fin k → ℝ` into score vectors
`Fin (k + 1) → ℝ`. -/
def embedRelScore {k : ℕ} (g : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons 0 (fun j ↦ -g j)

/-- Definitional expansion of `embedRelScore`. -/
theorem embedRelScore_def {k : ℕ} :
    embedRelScore (k := k) = fun g ↦ Fin.cons 0 (fun j ↦ -g j) := by rfl

/-- The `0`-th coordinate of `embedRelScore g` is `0`. -/
@[simp, grind =] theorem embedRelScore_zero {k : ℕ} (g : Fin k → ℝ) :
    embedRelScore g 0 = 0 := by
  simp [embedRelScore_def]

/-- The `j.succ`-th coordinate of `embedRelScore g` is `-g j`. -/
@[simp, grind =] theorem embedRelScore_succ {k : ℕ} (g : Fin k → ℝ) (j : Fin k) :
    embedRelScore g j.succ = -g j := by
  simp [embedRelScore_def]

/-- `embedRelScore` is a right inverse of `relDiffFirst`. -/
@[simp, grind =] theorem relDiffFirst_embedRelScore {k : ℕ} (g : Fin k → ℝ) :
    relDiffFirst (embedRelScore g) = g := by
  ext j
  simp [relDiffFirst_apply]

/-- Composing `embedRelScore` with `relDiffFirst` shifts `x` by `-x 0`. -/
theorem embedRelScore_relDiffFirst {k : ℕ} (x : Fin (k + 1) → ℝ) :
    embedRelScore (relDiffFirst x) = fun i ↦ x i + (-x 0) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · simp only [embedRelScore_succ, relDiffFirst_apply]
    ring

/-- `embedRelScore` is homogeneous with respect to scalar multiplication. -/
theorem embedRelScore_smul {k : ℕ} (c : ℝ) (g : Fin k → ℝ) :
    embedRelScore (c • g) = c • embedRelScore g := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · simp only [embedRelScore_succ, Pi.smul_apply, smul_eq_mul]
    ring

/-- `embedRelScore` is continuous on `Fin k → ℝ`. -/
theorem continuous_embedRelScore {k : ℕ} : Continuous (embedRelScore (k := k)) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa only [embedRelScore_zero] using continuous_const
  · simp only [embedRelScore_succ]
    exact (continuous_apply j).neg

/-- `embedRelScore` is Borel measurable on `Fin k → ℝ`. -/
theorem measurable_embedRelScore {k : ℕ} : Measurable (embedRelScore (k := k)) :=
  continuous_embedRelScore.measurable

/-- `embedRelScore` is injective. -/
theorem embedRelScore_injective {k : ℕ} : Function.Injective (embedRelScore (k := k)) := by
  intro g₁ g₂ h
  simpa only [relDiffFirst_embedRelScore] using congrArg relDiffFirst h

/-! ### Relative-margin-based surrogates -/

/-- A multiclass surrogate `φ` has relative-margin template `Γ` if `φ x i = Γ (relDiffFirst x) i`
for all `x` and `i`. -/
def HasRelativeMarginTemplate {k : ℕ}
    (φ : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ)
    (Γ : (Fin k → ℝ) → Fin (k + 1) → ℝ) : Prop :=
  ∀ (x : Fin (k + 1) → ℝ) (i : Fin (k + 1)), φ x i = Γ (relDiffFirst x) i

/-- Definitional expansion of `HasRelativeMarginTemplate`. -/
theorem hasRelativeMarginTemplate_def {k : ℕ}
    (φ : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ)
    (Γ : (Fin k → ℝ) → Fin (k + 1) → ℝ) :
    HasRelativeMarginTemplate φ Γ ↔
      ∀ (x : Fin (k + 1) → ℝ) (i : Fin (k + 1)), φ x i = Γ (relDiffFirst x) i := Iff.rfl

/-- Simp characterization of `HasRelativeMarginTemplate`. -/
@[simp, grind =] theorem hasRelativeMarginTemplate_iff {k : ℕ}
    {φ : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ}
    {Γ : (Fin k → ℝ) → Fin (k + 1) → ℝ} :
    HasRelativeMarginTemplate φ Γ ↔
      ∀ (x : Fin (k + 1) → ℝ) (i : Fin (k + 1)), φ x i = Γ (relDiffFirst x) i := Iff.rfl

/-- Any surrogate with a relative-margin template is invariant under constant coordinate shifts. -/
theorem HasRelativeMarginTemplate.apply_add_const {k : ℕ}
    {φ : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ}
    {Γ : (Fin k → ℝ) → Fin (k + 1) → ℝ}
    (h : HasRelativeMarginTemplate φ Γ) (x : Fin (k + 1) → ℝ) (c : ℝ) (i : Fin (k + 1)) :
    φ (fun j ↦ x j + c) i = φ x i := by
  rw [h, relDiffFirst_add_const, ← h]

/-- Evaluating a relative-margin surrogate at `embedRelScore g` recovers its template `Γ g`. -/
theorem HasRelativeMarginTemplate.apply_embedRelScore {k : ℕ}
    {φ : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ}
    {Γ : (Fin k → ℝ) → Fin (k + 1) → ℝ}
    (h : HasRelativeMarginTemplate φ Γ) (g : Fin k → ℝ) (i : Fin (k + 1)) :
    φ (embedRelScore g) i = Γ g i := by
  rw [h, relDiffFirst_embedRelScore]

/-- Projecting `x` via `embedRelScore (relDiffFirst x)` preserves a relative-margin surrogate. -/
theorem HasRelativeMarginTemplate.apply_embedRelScore_relDiffFirst {k : ℕ}
    {φ : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ}
    {Γ : (Fin k → ℝ) → Fin (k + 1) → ℝ}
    (h : HasRelativeMarginTemplate φ Γ) (x : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    φ (embedRelScore (relDiffFirst x)) i = φ x i := by
  rw [h.apply_embedRelScore, ← h]

/-- A multiclass surrogate `φ` is relative-margin-based if it admits a relative-margin template. -/
def IsRelativeMarginSurrogate {k : ℕ} (φ : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ) : Prop :=
  ∃ Γ : (Fin k → ℝ) → Fin (k + 1) → ℝ, HasRelativeMarginTemplate φ Γ

/-- Definitional expansion of `IsRelativeMarginSurrogate`. -/
theorem isRelativeMarginSurrogate_def {k : ℕ} (φ : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ) :
    IsRelativeMarginSurrogate φ ↔
      ∃ Γ : (Fin k → ℝ) → Fin (k + 1) → ℝ, HasRelativeMarginTemplate φ Γ := Iff.rfl

/-- Simp characterization of `IsRelativeMarginSurrogate`. -/
@[simp, grind =] theorem isRelativeMarginSurrogate_iff {k : ℕ}
    {φ : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ} :
    IsRelativeMarginSurrogate φ ↔
      ∃ Γ : (Fin k → ℝ) → Fin (k + 1) → ℝ, HasRelativeMarginTemplate φ Γ := Iff.rfl

/-- A multiclass surrogate is relative-margin-based if and only if it is invariant under constant
coordinate shifts. -/
theorem isRelativeMarginSurrogate_iff_shift_invariant {k : ℕ}
    {φ : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ} :
    IsRelativeMarginSurrogate φ ↔
      ∀ (x : Fin (k + 1) → ℝ) (c : ℝ) (i : Fin (k + 1)), φ (fun j ↦ x j + c) i = φ x i := by
  constructor
  · rintro ⟨Γ, hΓ⟩ x c i
    exact hΓ.apply_add_const x c i
  · intro hshift
    refine ⟨fun g i ↦ φ (embedRelScore g) i, fun x i ↦ ?_⟩
    dsimp only
    rw [embedRelScore_relDiffFirst, hshift x (-x 0) i]

/-- The discontinuous indicator surrogate is relative-margin-based. -/
theorem isRelativeMarginSurrogate_discontinuousSurrogate {k : ℕ} :
    IsRelativeMarginSurrogate (discontinuousSurrogate (k := k + 1)) := by
  rw [isRelativeMarginSurrogate_iff_shift_invariant]
  intro x c i
  simp [discontinuousSurrogate_apply, pred_add_const]

/-! ### Pairwise margin drops and two-stage PERM surrogates -/

/-- The pairwise margin-drop vector `j ↦ x a - x (a.succAbove j)` relative to class `a`. -/
def pairDiffDrop {k : ℕ} (x : Fin (k + 1) → ℝ) (a : Fin (k + 1)) : Fin k → ℝ :=
  fun j ↦ x a - x (a.succAbove j)

/-- Definitional expansion of `pairDiffDrop`. -/
theorem pairDiffDrop_def {k : ℕ} :
    pairDiffDrop (k := k) = fun x a j ↦ x a - x (a.succAbove j) := by rfl

/-- Evaluation of `pairDiffDrop` at `x`, `a`, and `j`. -/
@[simp, grind =] theorem pairDiffDrop_apply {k : ℕ} (x : Fin (k + 1) → ℝ)
    (a : Fin (k + 1)) (j : Fin k) :
    pairDiffDrop x a j = x a - x (a.succAbove j) := by rfl

/-- At `a = 0`, `pairDiffDrop x 0` coincides with `relDiffFirst x`. -/
@[simp] theorem pairDiffDrop_zero {k : ℕ} (x : Fin (k + 1) → ℝ) :
    pairDiffDrop x 0 = relDiffFirst x := by
  ext j
  simp [pairDiffDrop_apply, relDiffFirst_apply]

/-- Shifting every coordinate of `x` by a constant preserves `pairDiffDrop x a`. -/
theorem pairDiffDrop_add_const {k : ℕ} (x : Fin (k + 1) → ℝ) (c : ℝ) (a : Fin (k + 1)) :
    pairDiffDrop (fun i ↦ x i + c) a = pairDiffDrop x a := by
  ext j
  simp only [pairDiffDrop_apply]
  ring

/-- `pairDiffDrop` is homogeneous with respect to scalar multiplication. -/
theorem pairDiffDrop_smul {k : ℕ} (c : ℝ) (x : Fin (k + 1) → ℝ) (a : Fin (k + 1)) :
    pairDiffDrop (c • x) a = c • pairDiffDrop x a := by
  ext j
  simp only [pairDiffDrop_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- For fixed `a`, `x ↦ pairDiffDrop x a` is continuous. -/
theorem continuous_pairDiffDrop {k : ℕ} (a : Fin (k + 1)) :
    Continuous (fun x : Fin (k + 1) → ℝ ↦ pairDiffDrop x a) := by
  refine continuous_pi fun j ↦ ?_
  simp only [pairDiffDrop_apply]
  exact (continuous_apply a).sub (continuous_apply (a.succAbove j))

/-- For fixed `a`, `x ↦ pairDiffDrop x a` is Borel measurable. -/
theorem measurable_pairDiffDrop {k : ℕ} (a : Fin (k + 1)) :
    Measurable (fun x : Fin (k + 1) → ℝ ↦ pairDiffDrop x a) :=
  (continuous_pairDiffDrop a).measurable

/-- Separate permutation symmetry in both blocks of a two-stage template
`η : (Fin k₁ → ℝ) → (Fin k₂ → ℝ) → ℝ`. -/
def IsTwoStagePermSymmetric {k₁ k₂ : ℕ} (η : (Fin k₁ → ℝ) → (Fin k₂ → ℝ) → ℝ) : Prop :=
  ∀ (σ₁ : Equiv.Perm (Fin k₁)) (σ₂ : Equiv.Perm (Fin k₂))
    (u : Fin k₁ → ℝ) (v : Fin k₂ → ℝ), η (u ∘ σ₁) (v ∘ σ₂) = η u v

/-- Definitional expansion of `IsTwoStagePermSymmetric`. -/
theorem isTwoStagePermSymmetric_def {k₁ k₂ : ℕ} (η : (Fin k₁ → ℝ) → (Fin k₂ → ℝ) → ℝ) :
    IsTwoStagePermSymmetric η ↔
      ∀ (σ₁ : Equiv.Perm (Fin k₁)) (σ₂ : Equiv.Perm (Fin k₂))
        (u : Fin k₁ → ℝ) (v : Fin k₂ → ℝ), η (u ∘ σ₁) (v ∘ σ₂) = η u v := Iff.rfl

/-- Simp characterization of `IsTwoStagePermSymmetric`. -/
@[simp, grind =] theorem isTwoStagePermSymmetric_iff {k₁ k₂ : ℕ}
    {η : (Fin k₁ → ℝ) → (Fin k₂ → ℝ) → ℝ} :
    IsTwoStagePermSymmetric η ↔
      ∀ (σ₁ : Equiv.Perm (Fin k₁)) (σ₂ : Equiv.Perm (Fin k₂))
        (u : Fin k₁ → ℝ) (v : Fin k₂ → ℝ), η (u ∘ σ₁) (v ∘ σ₂) = η u v := Iff.rfl

/-- A two-stage surrogate `ψ` has two-stage PERM template `η` if `η` is two-stage permutation
symmetric and `ψ x y a₁ a₂ = η (pairDiffDrop x a₁) (pairDiffDrop y a₂)` everywhere. -/
def HasTwoStagePermTemplate {k₁ k₂ : ℕ}
    (ψ : (Fin (k₁ + 1) → ℝ) → (Fin (k₂ + 1) → ℝ) → Fin (k₁ + 1) → Fin (k₂ + 1) → ℝ)
    (η : (Fin k₁ → ℝ) → (Fin k₂ → ℝ) → ℝ) : Prop :=
  IsTwoStagePermSymmetric η ∧
    ∀ (x : Fin (k₁ + 1) → ℝ) (y : Fin (k₂ + 1) → ℝ) (a₁ : Fin (k₁ + 1)) (a₂ : Fin (k₂ + 1)),
      ψ x y a₁ a₂ = η (pairDiffDrop x a₁) (pairDiffDrop y a₂)

/-- Definitional expansion of `HasTwoStagePermTemplate`. -/
theorem hasTwoStagePermTemplate_def {k₁ k₂ : ℕ}
    (ψ : (Fin (k₁ + 1) → ℝ) → (Fin (k₂ + 1) → ℝ) → Fin (k₁ + 1) → Fin (k₂ + 1) → ℝ)
    (η : (Fin k₁ → ℝ) → (Fin k₂ → ℝ) → ℝ) :
    HasTwoStagePermTemplate ψ η ↔
      IsTwoStagePermSymmetric η ∧
        ∀ (x : Fin (k₁ + 1) → ℝ) (y : Fin (k₂ + 1) → ℝ) (a₁ : Fin (k₁ + 1)) (a₂ : Fin (k₂ + 1)),
          ψ x y a₁ a₂ = η (pairDiffDrop x a₁) (pairDiffDrop y a₂) := Iff.rfl

/-- Simp characterization of `HasTwoStagePermTemplate`. -/
@[simp, grind =] theorem hasTwoStagePermTemplate_iff {k₁ k₂ : ℕ}
    {ψ : (Fin (k₁ + 1) → ℝ) → (Fin (k₂ + 1) → ℝ) → Fin (k₁ + 1) → Fin (k₂ + 1) → ℝ}
    {η : (Fin k₁ → ℝ) → (Fin k₂ → ℝ) → ℝ} :
    HasTwoStagePermTemplate ψ η ↔
      IsTwoStagePermSymmetric η ∧
        ∀ (x : Fin (k₁ + 1) → ℝ) (y : Fin (k₂ + 1) → ℝ) (a₁ : Fin (k₁ + 1)) (a₂ : Fin (k₂ + 1)),
          ψ x y a₁ a₂ = η (pairDiffDrop x a₁) (pairDiffDrop y a₂) := Iff.rfl

/-- A two-stage surrogate is a two-stage PERM surrogate if it admits a two-stage PERM template. -/
def IsTwoStagePermSurrogate {k₁ k₂ : ℕ}
    (ψ : (Fin (k₁ + 1) → ℝ) → (Fin (k₂ + 1) → ℝ) → Fin (k₁ + 1) → Fin (k₂ + 1) → ℝ) : Prop :=
  ∃ η : (Fin k₁ → ℝ) → (Fin k₂ → ℝ) → ℝ, HasTwoStagePermTemplate ψ η

/-- Definitional expansion of `IsTwoStagePermSurrogate`. -/
theorem isTwoStagePermSurrogate_def {k₁ k₂ : ℕ}
    (ψ : (Fin (k₁ + 1) → ℝ) → (Fin (k₂ + 1) → ℝ) → Fin (k₁ + 1) → Fin (k₂ + 1) → ℝ) :
    IsTwoStagePermSurrogate ψ ↔
      ∃ η : (Fin k₁ → ℝ) → (Fin k₂ → ℝ) → ℝ, HasTwoStagePermTemplate ψ η := Iff.rfl

/-- Simp characterization of `IsTwoStagePermSurrogate`. -/
@[simp, grind =] theorem isTwoStagePermSurrogate_iff {k₁ k₂ : ℕ}
    {ψ : (Fin (k₁ + 1) → ℝ) → (Fin (k₂ + 1) → ℝ) → Fin (k₁ + 1) → Fin (k₂ + 1) → ℝ} :
    IsTwoStagePermSurrogate ψ ↔
      ∃ η : (Fin k₁ → ℝ) → (Fin k₂ → ℝ) → ℝ, HasTwoStagePermTemplate ψ η := Iff.rfl

private theorem exists_perm_succAbove_comp {k : ℕ}
    (σ : Equiv.Perm (Fin (k + 1))) (a : Fin (k + 1)) :
    ∃ τ : Equiv.Perm (Fin k),
      ∀ j : Fin k, σ ((σ.symm a).succAbove j) = a.succAbove (τ j) := by
  have hne : ∀ j : Fin k, σ ((σ.symm a).succAbove j) ≠ a := by
    intro j heq
    have h1 : (σ.symm a).succAbove j = σ.symm a := by
      simpa using congrArg σ.symm heq
    exact Fin.succAbove_ne (σ.symm a) j h1
  have hex : ∀ j : Fin k, ∃ l : Fin k, a.succAbove l = σ ((σ.symm a).succAbove j) :=
    fun j ↦ Fin.exists_succAbove_eq (hne j)
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have h1 : σ ((σ.symm a).succAbove j₁) = σ ((σ.symm a).succAbove j₂) := by
      rw [← hf j₁, ← hf j₂, heq]
    exact Fin.succAbove_right_injective (σ.injective h1)
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  refine ⟨Equiv.ofBijective f hf_bij, fun j ↦ ?_⟩
  exact (hf j).symm

private theorem exists_perm_pairDiffDrop {k : ℕ}
    (σ : Equiv.Perm (Fin (k + 1))) (a : Fin (k + 1)) :
    ∃ τ : Equiv.Perm (Fin k),
      ∀ x : Fin (k + 1) → ℝ, pairDiffDrop (x ∘ σ) (σ.symm a) = pairDiffDrop x a ∘ τ := by
  obtain ⟨τ, hτ⟩ := exists_perm_succAbove_comp σ a
  refine ⟨τ, fun x ↦ ?_⟩
  ext j
  simp [pairDiffDrop_apply, hτ j]

/-- Permutation equivariance of any surrogate admitting a two-stage PERM template. -/
theorem HasTwoStagePermTemplate.perm_equivariant {k₁ k₂ : ℕ}
    {ψ : (Fin (k₁ + 1) → ℝ) → (Fin (k₂ + 1) → ℝ) → Fin (k₁ + 1) → Fin (k₂ + 1) → ℝ}
    {η : (Fin k₁ → ℝ) → (Fin k₂ → ℝ) → ℝ}
    (h : HasTwoStagePermTemplate ψ η)
    (σ₁ : Equiv.Perm (Fin (k₁ + 1))) (σ₂ : Equiv.Perm (Fin (k₂ + 1)))
    (x : Fin (k₁ + 1) → ℝ) (y : Fin (k₂ + 1) → ℝ)
    (a₁ : Fin (k₁ + 1)) (a₂ : Fin (k₂ + 1)) :
    ψ (x ∘ σ₁) (y ∘ σ₂) (σ₁.symm a₁) (σ₂.symm a₂) = ψ x y a₁ a₂ := by
  obtain ⟨τ₁, hτ₁⟩ := exists_perm_pairDiffDrop σ₁ a₁
  obtain ⟨τ₂, hτ₂⟩ := exists_perm_pairDiffDrop σ₂ a₂
  rw [h.2, h.2, hτ₁ x, hτ₂ y, h.1 τ₁ τ₂]

/-- Simultaneous shift invariance in both score vectors for any two-stage PERM surrogate. -/
theorem HasTwoStagePermTemplate.apply_add_const {k₁ k₂ : ℕ}
    {ψ : (Fin (k₁ + 1) → ℝ) → (Fin (k₂ + 1) → ℝ) → Fin (k₁ + 1) → Fin (k₂ + 1) → ℝ}
    {η : (Fin k₁ → ℝ) → (Fin k₂ → ℝ) → ℝ}
    (h : HasTwoStagePermTemplate ψ η)
    (x : Fin (k₁ + 1) → ℝ) (y : Fin (k₂ + 1) → ℝ) (c₁ c₂ : ℝ)
    (a₁ : Fin (k₁ + 1)) (a₂ : Fin (k₂ + 1)) :
    ψ (fun i ↦ x i + c₁) (fun j ↦ y j + c₂) a₁ a₂ = ψ x y a₁ a₂ := by
  rw [h.2, h.2, pairDiffDrop_add_const, pairDiffDrop_add_const]

/-! ### Smoothed surrogates: density CDF, kernel-smoothed, and product-smoothed -/

/-- The cumulative distribution function associated with a real-valued density `κ : ℝ → ℝ`. -/
noncomputable def cdfOfDensity (κ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Set.Iic t, κ u ∂MeasureTheory.volume

/-- Definitional expansion of `cdfOfDensity`. -/
theorem cdfOfDensity_def :
    cdfOfDensity = fun κ t ↦ ∫ u in Set.Iic t, κ u ∂MeasureTheory.volume := by rfl

/-- Evaluation of `cdfOfDensity` at `κ` and `t`. -/
@[simp] theorem cdfOfDensity_apply (κ : ℝ → ℝ) (t : ℝ) :
    cdfOfDensity κ t = ∫ u in Set.Iic t, κ u ∂MeasureTheory.volume := by rfl

/-- If `κ` is pointwise nonnegative, then `cdfOfDensity κ t ≥ 0` for all `t`. -/
theorem cdfOfDensity_nonneg {κ : ℝ → ℝ} (hκ : ∀ u, 0 ≤ κ u) (t : ℝ) :
    0 ≤ cdfOfDensity κ t := by
  rw [cdfOfDensity_apply]
  exact MeasureTheory.integral_nonneg hκ

/-- If `κ` is pointwise nonnegative and integrable, then `cdfOfDensity κ` is monotone. -/
theorem cdfOfDensity_mono {κ : ℝ → ℝ} (hκ_nn : ∀ u, 0 ≤ κ u)
    (hκ_int : MeasureTheory.Integrable κ MeasureTheory.volume) :
    Monotone (cdfOfDensity κ) := by
  intro a b hab
  rw [cdfOfDensity_apply, cdfOfDensity_apply]
  exact MeasureTheory.setIntegral_mono_set hκ_int.integrableOn
    (Filter.Eventually.of_forall hκ_nn)
    (Filter.Eventually.of_forall fun _ hu ↦ le_trans hu hab)

/-- If `κ` is pointwise nonnegative with total integral `1`, then `cdfOfDensity κ t ≤ 1`. -/
theorem cdfOfDensity_le_one {κ : ℝ → ℝ} (hκ_nn : ∀ u, 0 ≤ κ u)
    (hκ_one : ∫ u : ℝ, κ u ∂MeasureTheory.volume = 1) (t : ℝ) :
    cdfOfDensity κ t ≤ 1 := by
  have hκ_int : MeasureTheory.Integrable κ MeasureTheory.volume :=
    MeasureTheory.integrable_of_integral_eq_one hκ_one
  rw [cdfOfDensity_apply, ← hκ_one]
  calc ∫ u in Set.Iic t, κ u ∂MeasureTheory.volume
      ≤ ∫ u in Set.univ, κ u ∂MeasureTheory.volume :=
        MeasureTheory.setIntegral_mono_set hκ_int.integrableOn
          (Filter.Eventually.of_forall hκ_nn)
          (Filter.Eventually.of_forall fun _ _ ↦ Set.mem_univ _)
    _ = ∫ u : ℝ, κ u ∂MeasureTheory.volume := MeasureTheory.setIntegral_univ

/-- The kernel-smoothed multiclass surrogate obtained by convolving `discontinuousSurrogate` with
the product density `u ↦ ∏ i, κ (u i)` and scaling by `C`. -/
noncomputable def kernelSurrogate {k : ℕ} [NeZero k]
    (C : ℝ) (κ : ℝ → ℝ) (x : Fin k → ℝ) (j : Fin k) : ℝ :=
  C * ∫ u : Fin k → ℝ,
    discontinuousSurrogate (x - u) j * (∏ i : Fin k, κ (u i)) ∂MeasureTheory.volume

/-- Definitional expansion of `kernelSurrogate`. -/
theorem kernelSurrogate_def {k : ℕ} [NeZero k] :
    kernelSurrogate (k := k) = fun C κ x j ↦
      C * ∫ u : Fin k → ℝ,
        discontinuousSurrogate (x - u) j * (∏ i : Fin k, κ (u i)) ∂MeasureTheory.volume := by rfl

/-- Evaluation of `kernelSurrogate` at `C`, `κ`, `x`, and `j`. -/
@[simp] theorem kernelSurrogate_apply {k : ℕ} [NeZero k]
    (C : ℝ) (κ : ℝ → ℝ) (x : Fin k → ℝ) (j : Fin k) :
    kernelSurrogate C κ x j =
      C * ∫ u : Fin k → ℝ,
        discontinuousSurrogate (x - u) j * (∏ i : Fin k, κ (u i)) ∂MeasureTheory.volume := by rfl

/-- For `C ≥ 0` and nonnegative density `κ`, `kernelSurrogate C κ x j ≥ 0`. -/
theorem kernelSurrogate_nonneg {k : ℕ} [NeZero k] {C : ℝ} {κ : ℝ → ℝ}
    (hC : 0 ≤ C) (hκ : ∀ t, 0 ≤ κ t) (x : Fin k → ℝ) (j : Fin k) :
    0 ≤ kernelSurrogate C κ x j := by
  rw [kernelSurrogate_apply]
  refine mul_nonneg hC (MeasureTheory.integral_nonneg fun u ↦ ?_)
  exact mul_nonneg (discontinuousSurrogate_nonneg (x - u) j)
    (Finset.prod_nonneg fun i _ ↦ hκ (u i))

/-- Shifting every coordinate of `x` by a constant preserves `kernelSurrogate C κ x j`. -/
theorem kernelSurrogate_add_const {k : ℕ} [NeZero k]
    (C : ℝ) (κ : ℝ → ℝ) (x : Fin k → ℝ) (c : ℝ) (j : Fin k) :
    kernelSurrogate C κ (fun i ↦ x i + c) j = kernelSurrogate C κ x j := by
  rw [kernelSurrogate_apply, kernelSurrogate_apply]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hshift : (fun i ↦ x i + c) - u = fun i ↦ (x - u) i + c := by
    ext i
    simp only [Pi.sub_apply]
    ring
  rw [hshift, discontinuousSurrogate_apply, discontinuousSurrogate_apply, pred_add_const]

private theorem integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : MeasureTheory.Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, MeasureTheory.Integrable (f j) μ :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [MeasureTheory.integral_add hfi (integrable_finset_sum_real s hfs), ih hfs]

/-- Whenever `κ` is integrable with total integral `1`, the coordinates of `kernelSurrogate C κ x`
sum to `C`. -/
theorem sum_kernelSurrogate {k : ℕ} [NeZero k]
    (C : ℝ) {κ : ℝ → ℝ} (hκ_int : MeasureTheory.Integrable κ MeasureTheory.volume)
    (hκ_one : ∫ t : ℝ, κ t ∂MeasureTheory.volume = 1) (x : Fin k → ℝ) :
    ∑ j : Fin k, kernelSurrogate C κ x j = C := by
  simp only [kernelSurrogate_apply]
  rw [← Finset.mul_sum]
  have hprod_int : MeasureTheory.Integrable (fun u : Fin k → ℝ ↦ ∏ i : Fin k, κ (u i))
      MeasureTheory.volume := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod (f := fun (_ : Fin k) ↦ κ) (fun _ ↦ hκ_int)
  have hterm_int : ∀ j : Fin k,
      MeasureTheory.Integrable
        (fun u : Fin k → ℝ ↦ discontinuousSurrogate (x - u) j * (∏ i : Fin k, κ (u i)))
        MeasureTheory.volume := by
    intro j
    have hmeas : Measurable (fun u : Fin k → ℝ ↦ discontinuousSurrogate (x - u) j) := by
      have hpred_sub : Measurable (fun u : Fin k → ℝ ↦ pred (x - u)) :=
        measurable_pred.comp (continuous_const.sub continuous_id).measurable
      have hset : MeasurableSet {u : Fin k → ℝ | j = pred (x - u)} :=
        measurableSet_eq_fun measurable_const hpred_sub
      simpa only [discontinuousSurrogate_apply] using
        (measurable_const.ite hset measurable_const)
    refine hprod_int.mono (hmeas.aestronglyMeasurable.mul hprod_int.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (discontinuousSurrogate_nonneg (x - u) j)]
    exact mul_le_of_le_one_left (norm_nonneg (∏ i : Fin k, κ (u i)))
      (discontinuousSurrogate_le_one (x - u) j)
  rw [← integral_finset_sum_real Finset.univ (fun j _ ↦ hterm_int j)]
  have hsum_eq :
      (fun u : Fin k → ℝ ↦
        ∑ j : Fin k, discontinuousSurrogate (x - u) j * (∏ i : Fin k, κ (u i))) =
      fun u : Fin k → ℝ ↦ ∏ i : Fin k, κ (u i) := by
    ext u
    rw [← Finset.sum_mul, sum_discontinuousSurrogate, one_mul]
  rw [hsum_eq, MeasureTheory.integral_fintype_prod_volume_eq_pow, hκ_one, one_pow, mul_one]

/-- Whenever `κ` is integrable with total integral `1`, `kernelSurrogate C κ` is symmetric with
constant sum `C`. -/
theorem isSymmetricSurrogate_kernelSurrogate {k : ℕ} [NeZero k]
    (C : ℝ) {κ : ℝ → ℝ} (hκ_int : MeasureTheory.Integrable κ MeasureTheory.volume)
    (hκ_one : ∫ t : ℝ, κ t ∂MeasureTheory.volume = 1) :
    IsSymmetricSurrogate (kernelSurrogate (k := k) C κ) C :=
  isSymmetricSurrogate_iff.mpr fun x ↦ sum_kernelSurrogate C hκ_int hκ_one x

/-- For every `k`, `kernelSurrogate (k := k + 1) C κ` is relative-margin-based. -/
theorem isRelativeMarginSurrogate_kernelSurrogate {k : ℕ} (C : ℝ) (κ : ℝ → ℝ) :
    IsRelativeMarginSurrogate (kernelSurrogate (k := k + 1) C κ) := by
  rw [isRelativeMarginSurrogate_iff_shift_invariant]
  intro x c j
  exact kernelSurrogate_add_const C κ x c j

/-- The product-based smoothed multiclass surrogate `C * ∏ i ≠ j, τ (x j - x i)`. -/
def productSurrogate {k : ℕ} (C : ℝ) (τ : ℝ → ℝ) (x : Fin k → ℝ) (j : Fin k) : ℝ :=
  C * ∏ i ∈ Finset.univ.erase j, τ (x j - x i)

/-- Definitional expansion of `productSurrogate`. -/
theorem productSurrogate_def {k : ℕ} :
    productSurrogate (k := k) =
      fun C τ x j ↦ C * ∏ i ∈ Finset.univ.erase j, τ (x j - x i) := by rfl

/-- Evaluation of `productSurrogate` at `C`, `τ`, `x`, and `j`. -/
@[simp, grind =] theorem productSurrogate_apply {k : ℕ}
    (C : ℝ) (τ : ℝ → ℝ) (x : Fin k → ℝ) (j : Fin k) :
    productSurrogate C τ x j = C * ∏ i ∈ Finset.univ.erase j, τ (x j - x i) := by rfl

/-- For `C ≥ 0` and nonnegative `τ`, `productSurrogate C τ x j ≥ 0`. -/
theorem productSurrogate_nonneg {k : ℕ} {C : ℝ} {τ : ℝ → ℝ}
    (hC : 0 ≤ C) (hτ : ∀ t, 0 ≤ τ t) (x : Fin k → ℝ) (j : Fin k) :
    0 ≤ productSurrogate C τ x j := by
  rw [productSurrogate_apply]
  exact mul_nonneg hC (Finset.prod_nonneg fun i _ ↦ hτ _)

/-- Shifting every coordinate of `x` by a constant preserves `productSurrogate C τ x j`. -/
theorem productSurrogate_add_const {k : ℕ}
    (C : ℝ) (τ : ℝ → ℝ) (x : Fin k → ℝ) (c : ℝ) (j : Fin k) :
    productSurrogate C τ (fun i ↦ x i + c) j = productSurrogate C τ x j := by
  simp only [productSurrogate_apply, add_sub_add_right_eq_sub]

/-- The canonical relative-margin template associated with `productSurrogate C τ`. -/
def productSurrogateTemplate {k : ℕ} (C : ℝ) (τ : ℝ → ℝ)
    (g : Fin k → ℝ) (i : Fin (k + 1)) : ℝ :=
  productSurrogate C τ (embedRelScore g) i

/-- Definitional expansion of `productSurrogateTemplate`. -/
theorem productSurrogateTemplate_def {k : ℕ} :
    productSurrogateTemplate (k := k) =
      fun C τ g i ↦ productSurrogate C τ (embedRelScore g) i := by rfl

/-- Evaluation of `productSurrogateTemplate` at `C`, `τ`, `g`, and `i`. -/
@[simp, grind =] theorem productSurrogateTemplate_apply {k : ℕ}
    (C : ℝ) (τ : ℝ → ℝ) (g : Fin k → ℝ) (i : Fin (k + 1)) :
    productSurrogateTemplate C τ g i = productSurrogate C τ (embedRelScore g) i := by rfl

/-- Explicit formula for the `0`-th coordinate of `productSurrogateTemplate`. -/
theorem productSurrogateTemplate_zero {k : ℕ}
    (C : ℝ) (τ : ℝ → ℝ) (g : Fin k → ℝ) :
    productSurrogateTemplate C τ g 0 = C * ∏ l : Fin k, τ (g l) := by
  rw [productSurrogateTemplate_apply, productSurrogate_apply]
  congr 1
  have himg : Finset.univ.erase (0 : Fin (k + 1)) = Finset.univ.image Fin.succ := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    constructor
    · intro hi
      exact ⟨i.pred hi, Fin.succ_pred i hi⟩
    · rintro ⟨l, rfl⟩
      exact Fin.succ_ne_zero l
  rw [himg, Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective k h)]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  simp

/-- Explicit formula for the `j.succ`-th coordinate of `productSurrogateTemplate`. -/
theorem productSurrogateTemplate_succ {k : ℕ}
    (C : ℝ) (τ : ℝ → ℝ) (g : Fin k → ℝ) (j : Fin k) :
    productSurrogateTemplate C τ g j.succ =
      C * (τ (-g j) * ∏ l ∈ Finset.univ.erase j, τ (g l - g j)) := by
  rw [productSurrogateTemplate_apply, productSurrogate_apply]
  congr 1
  have hmem0 : (0 : Fin (k + 1)) ∈ Finset.univ.erase j.succ :=
    Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hmem0]
  have h0 : embedRelScore g j.succ - embedRelScore g 0 = -g j := by simp
  rw [h0]
  congr 1
  have himg : (Finset.univ.erase j.succ).erase (0 : Fin (k + 1)) =
      (Finset.univ.erase j).image Fin.succ := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
    constructor
    · rintro ⟨hi0, hij⟩
      refine ⟨i.pred hi0, ?_, Fin.succ_pred i hi0⟩
      intro heq
      apply hij
      simpa only [Fin.succ_pred] using congrArg Fin.succ heq
    · rintro ⟨l, hlj, rfl⟩
      exact ⟨Fin.succ_ne_zero l, fun h ↦ hlj (Fin.succ_injective k h)⟩
  rw [himg, Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective k h)]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  simp only [embedRelScore_succ]
  congr 1
  ring

/-- `productSurrogate C τ` admits `productSurrogateTemplate C τ` as a relative-margin template. -/
theorem hasRelativeMarginTemplate_productSurrogate {k : ℕ} (C : ℝ) (τ : ℝ → ℝ) :
    HasRelativeMarginTemplate
      (productSurrogate (k := k + 1) C τ)
      (productSurrogateTemplate (k := k) C τ) := by
  intro x i
  rw [productSurrogateTemplate_apply, embedRelScore_relDiffFirst,
    productSurrogate_add_const]

/-- `productSurrogate (k := k + 1) C τ` is relative-margin-based. -/
theorem isRelativeMarginSurrogate_productSurrogate {k : ℕ} (C : ℝ) (τ : ℝ → ℝ) :
    IsRelativeMarginSurrogate (productSurrogate (k := k + 1) C τ) :=
  ⟨productSurrogateTemplate C τ, hasRelativeMarginTemplate_productSurrogate C τ⟩

/-! ### Non-degenerate witnesses -/

/-- The negative double-sum exponential pairwise surrogate is a two-stage PERM surrogate for all
`k₁, k₂ : ℕ`. -/
theorem isTwoStagePermSurrogate_negSumExp {k₁ k₂ : ℕ} :
    IsTwoStagePermSurrogate (k₁ := k₁) (k₂ := k₂)
      (fun x y a₁ a₂ ↦ - ∑ i : Fin (k₁ + 1), ∑ j : Fin (k₂ + 1),
        Real.exp (-(x a₁ - x i + y a₂ - y j))) := by
  let η : (Fin k₁ → ℝ) → (Fin k₂ → ℝ) → ℝ := fun u v ↦
    -((1 + ∑ l₁ : Fin k₁, Real.exp (-u l₁)) * (1 + ∑ l₂ : Fin k₂, Real.exp (-v l₂)))
  refine ⟨η, ?_, ?_⟩
  · intro σ₁ σ₂ u v
    dsimp only [η]
    have h1 : ∑ l₁ : Fin k₁, Real.exp (-(u ∘ σ₁) l₁) = ∑ l₁ : Fin k₁, Real.exp (-u l₁) :=
      Equiv.sum_comp σ₁ (fun l₁ ↦ Real.exp (-u l₁))
    have h2 : ∑ l₂ : Fin k₂, Real.exp (-(v ∘ σ₂) l₂) = ∑ l₂ : Fin k₂, Real.exp (-v l₂) :=
      Equiv.sum_comp σ₂ (fun l₂ ↦ Real.exp (-v l₂))
    rw [h1, h2]
  · intro x y a₁ a₂
    dsimp only [η]
    congr 1
    have hsplit :
        (∑ i : Fin (k₁ + 1), ∑ j : Fin (k₂ + 1), Real.exp (-(x a₁ - x i + y a₂ - y j))) =
        (∑ i : Fin (k₁ + 1), Real.exp (-(x a₁ - x i))) *
          (∑ j : Fin (k₂ + 1), Real.exp (-(y a₂ - y j))) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit, Fin.sum_univ_succAbove _ a₁, Fin.sum_univ_succAbove _ a₂]
    simp [pairDiffDrop_apply]

/-- Non-degenerate two-stage PERM witness on `3` and `2` classes (`k₁ = 2`, `k₂ = 1`): the negative
double-sum exponential pairwise surrogate is a two-stage PERM surrogate. -/
theorem exists_twoStagePermSurrogate_finThree_finTwo :
    ∃ ψ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Fin 3 → Fin 2 → ℝ,
      IsTwoStagePermSurrogate (k₁ := 2) (k₂ := 1) ψ ∧
        ∀ x y a₁ a₂,
          ψ x y a₁ a₂ = - ∑ i : Fin 3, ∑ j : Fin 2, Real.exp (-(x a₁ - x i + y a₂ - y j)) :=
  ⟨fun x y a₁ a₂ ↦ - ∑ i : Fin 3, ∑ j : Fin 2, Real.exp (-(x a₁ - x i + y a₂ - y j)),
    isTwoStagePermSurrogate_negSumExp, fun _ _ _ _ ↦ rfl⟩

/-- Non-degenerate `Fin 3` product-surrogate witness: with the logistic sigmoid
`u ↦ (1 + exp (-u))⁻¹`, `productSurrogate` is pointwise nonnegative and relative-margin-based. -/
theorem exists_logistic_productSurrogate_finThree :
    let τ : ℝ → ℝ := fun u ↦ (1 + Real.exp (-u))⁻¹
    (∀ x j, 0 ≤ productSurrogate (k := 3) 1 τ x j) ∧
      IsRelativeMarginSurrogate (k := 2) (productSurrogate (k := 3) 1 τ) := by
  refine ⟨fun x j ↦ productSurrogate_nonneg zero_le_one (fun t ↦ ?_) x j,
    isRelativeMarginSurrogate_productSurrogate 1 _⟩
  exact inv_nonneg.mpr (by linarith [Real.exp_pos (-t)])

end Statistics.Classification
