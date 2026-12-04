module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Variational Source Conditions and Projection Characterization

This module develops variational source conditions in real inner product spaces and proves the
Hohage--Weidling projection characterization together with Tikhonov regularization error bounds.

Given `T : X → Y` from a real inner product space `X` to a seminormed additive group `Y`, a
feasible set `D : Set X`, a reference point `f₀ : X`, and `ψ : ℝ → ℝ`,
`IsVariationalSourceCond T D f₀ ψ` requires
`2 * ⟪f₀, f₀ - f⟫_ℝ ≤ (1 / 2) * ‖f - f₀‖ ^ 2 + ψ (‖T f - T f₀‖ ^ 2)` for all `f ∈ D`.
An index function `ψ` (`IsIndexFunction ψ`) is continuous and monotone nondecreasing on `[0, ∞)`
with `ψ 0 = 0`; a concave index function (`IsConcaveIndexFunction ψ`) is additionally concave on
`[0, ∞)`. For symmetric operators `P r : X →L[ℝ] X` (`r ∈ S`) satisfying `(C₁)` and `(C₂)` on
`D ∩ closedBall f₀ (4 * ‖f₀‖)`, the envelope
`variationalSourceFn S c κ σ δ = 2 * sInf ((fun r ↦ (c + 1) ^ 2 * κ r ^ 2 + σ r * √δ) '' S)`
gives `IsVariationalSourceCond T D f₀ (variationalSourceFn S c κ σ)` and, when `sInf (κ '' S) = 0`,
is a concave index function.

## Main declarations

* `InnerProductSpace.IsIndexFunction`, `InnerProductSpace.IsConcaveIndexFunction`,
  `InnerProductSpace.IsVariationalSourceCond`: index functions and variational source conditions
  with `_def`, `@[simp, grind =] _iff`, and `.apply` API.
* `InnerProductSpace.variationalSourceFn`, `InnerProductSpace.variationalSourceFn_nonneg`,
  `InnerProductSpace.variationalSourceFn_le`,
  `InnerProductSpace.variationalSourceFn_zero_eq_zero`,
  `InnerProductSpace.monotoneOn_variationalSourceFn`,
  `InnerProductSpace.concaveOn_variationalSourceFn`,
  `InnerProductSpace.continuousOn_variationalSourceFn`,
  `InnerProductSpace.isIndexFunction_variationalSourceFn`,
  `InnerProductSpace.isConcaveIndexFunction_variationalSourceFn`: analytic properties of
  `variationalSourceFn`.
* `InnerProductSpace.isVariationalSourceCond_of_proj`,
  `InnerProductSpace.isVariationalSourceCond_of_proj_norm`,
  `InnerProductSpace.isVariationalSourceCond_of_submodule`: Hohage--Weidling projection
  characterization for symmetric operators, symmetric idempotents, and closed submodules.
* `InnerProductSpace.norm_sub_sq_le_of_isMinOn_isVariationalSourceCond`,
  `InnerProductSpace.norm_sub_le_of_isMinOn_isVariationalSourceCond`,
  `InnerProductSpace.exists_alpha_norm_sub_le_of_hasDerivAt`: Tikhonov regularization error rates.
* `InnerProductSpace.invSuccDiagLp2`, `InnerProductSpace.cutoffProjLp2`,
  `InnerProductSpace.geomDecaySeqLp2`, `InnerProductSpace.invSuccDiagLp2_variationalSource_witness`,
  `InnerProductSpace.fstCoordProjFinTwo`, `InnerProductSpace.finTwo_variationalSource_witness`,
  `InnerProductSpace.not_isVariationalSourceCond_ker_finTwo`,
  `InnerProductSpace.variationalSourceFn_sharpness_witness`: infinite-dimensional `ℓ²(ℕ)`,
  degenerate `EuclideanSpace ℝ (Fin 2)`, and `sInf (κ '' S) > 0` sharpness witnesses.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace

namespace InnerProductSpace

/-! ### Index functions and variational source conditions -/

section Predicates

/-- A real function `ψ : ℝ → ℝ` is an *index function* if it is continuous on `[0, ∞)`, monotone
nondecreasing on `[0, ∞)`, and satisfies `ψ 0 = 0`. -/
def IsIndexFunction (ψ : ℝ → ℝ) : Prop :=
  ContinuousOn ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧ ψ 0 = 0

/-- Definitional expansion of `InnerProductSpace.IsIndexFunction`. -/
theorem isIndexFunction_def (ψ : ℝ → ℝ) :
    IsIndexFunction ψ = (ContinuousOn ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧ ψ 0 = 0) :=
  rfl

/-- Characterization of `InnerProductSpace.IsIndexFunction`. -/
@[simp, grind =]
theorem isIndexFunction_iff {ψ : ℝ → ℝ} :
    IsIndexFunction ψ ↔ ContinuousOn ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧ ψ 0 = 0 :=
  Iff.rfl

/-- An index function is continuous on `[0, ∞)`. -/
theorem IsIndexFunction.continuousOn {ψ : ℝ → ℝ} (hψ : IsIndexFunction ψ) :
    ContinuousOn ψ (Ici 0) :=
  hψ.1

/-- An index function is monotone nondecreasing on `[0, ∞)`. -/
theorem IsIndexFunction.monotoneOn {ψ : ℝ → ℝ} (hψ : IsIndexFunction ψ) :
    MonotoneOn ψ (Ici 0) :=
  hψ.2.1

/-- An index function vanishes at `0`. -/
theorem IsIndexFunction.zero {ψ : ℝ → ℝ} (hψ : IsIndexFunction ψ) : ψ 0 = 0 :=
  hψ.2.2

/-- An index function is nonnegative on `[0, ∞)`. -/
theorem IsIndexFunction.nonneg {ψ : ℝ → ℝ} (hψ : IsIndexFunction ψ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ψ t := by
  simpa only [hψ.zero] using hψ.monotoneOn self_mem_Ici ht ht

/-- An index function is right-continuous at `0`. -/
theorem IsIndexFunction.continuousWithinAt_zero {ψ : ℝ → ℝ} (hψ : IsIndexFunction ψ) :
    ContinuousWithinAt ψ (Ici 0) 0 :=
  hψ.continuousOn.continuousWithinAt self_mem_Ici

/-- An index function converges to `0` as `t → 0⁺` within `[0, ∞)`. -/
theorem IsIndexFunction.tendsto_zero {ψ : ℝ → ℝ} (hψ : IsIndexFunction ψ) :
    Tendsto ψ (𝓝[≥] 0) (𝓝 0) := by
  have h := hψ.continuousWithinAt_zero
  rwa [ContinuousWithinAt, hψ.zero] at h

/-- Multiplying an index function by a nonnegative scalar preserves `IsIndexFunction`. -/
theorem IsIndexFunction.smul {ψ : ℝ → ℝ} (hψ : IsIndexFunction ψ) {c : ℝ} (hc : 0 ≤ c) :
    IsIndexFunction (fun t ↦ c * ψ t) :=
  ⟨continuousOn_const.mul hψ.continuousOn,
    fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hψ.monotoneOn hx hy hxy) hc,
    by simp [hψ.zero]⟩

/-- A *concave index function* is an index function that is concave on `[0, ∞)`. -/
def IsConcaveIndexFunction (ψ : ℝ → ℝ) : Prop :=
  IsIndexFunction ψ ∧ ConcaveOn ℝ (Ici 0) ψ

/-- Definitional expansion of `InnerProductSpace.IsConcaveIndexFunction`. -/
theorem isConcaveIndexFunction_def (ψ : ℝ → ℝ) :
    IsConcaveIndexFunction ψ = (IsIndexFunction ψ ∧ ConcaveOn ℝ (Ici 0) ψ) :=
  rfl

/-- Characterization of `InnerProductSpace.IsConcaveIndexFunction`. -/
@[simp, grind =]
theorem isConcaveIndexFunction_iff {ψ : ℝ → ℝ} :
    IsConcaveIndexFunction ψ ↔ IsIndexFunction ψ ∧ ConcaveOn ℝ (Ici 0) ψ :=
  Iff.rfl

/-- Extract `IsIndexFunction` from `IsConcaveIndexFunction`. -/
theorem IsConcaveIndexFunction.isIndexFunction {ψ : ℝ → ℝ} (hψ : IsConcaveIndexFunction ψ) :
    IsIndexFunction ψ :=
  hψ.1

/-- Extract concavity on `[0, ∞)` from `IsConcaveIndexFunction`. -/
theorem IsConcaveIndexFunction.concaveOn {ψ : ℝ → ℝ} (hψ : IsConcaveIndexFunction ψ) :
    ConcaveOn ℝ (Ici 0) ψ :=
  hψ.2

/-- Multiplying a concave index function by a nonnegative scalar preserves concavity and the index
properties. -/
theorem IsConcaveIndexFunction.smul {ψ : ℝ → ℝ} (hψ : IsConcaveIndexFunction ψ) {c : ℝ}
    (hc : 0 ≤ c) :
    IsConcaveIndexFunction (fun t ↦ c * ψ t) :=
  ⟨hψ.isIndexFunction.smul hc, hψ.concaveOn.smul hc⟩

/-- The square-root multiplier `t ↦ c * √t` is a concave index function for every `c ≥ 0`. -/
theorem isConcaveIndexFunction_sqrt_mul {c : ℝ} (hc : 0 ≤ c) :
    IsConcaveIndexFunction (fun t ↦ c * Real.sqrt t) := by
  refine ⟨⟨continuousOn_const.mul Real.continuous_sqrt.continuousOn,
    fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) hc,
    by simp⟩, ?_⟩
  simpa only [smul_eq_mul] using Real.strictConcaveOn_sqrt.concaveOn.smul hc

section VSC

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [SeminormedAddCommGroup Y]

/-- The *variational source condition* for an operator `T : X → Y`, feasible domain `D : Set X`,
reference element `f₀ : X`, and index-type function `ψ : ℝ → ℝ`:
`2 * ⟪f₀, f₀ - f⟫_ℝ ≤ (1 / 2) * ‖f - f₀‖ ^ 2 + ψ (‖T f - T f₀‖ ^ 2)` for every `f ∈ D`. -/
def IsVariationalSourceCond (T : X → Y) (D : Set X) (f₀ : X) (ψ : ℝ → ℝ) : Prop :=
  ∀ f ∈ D, 2 * ⟪f₀, f₀ - f⟫_ℝ ≤ (1 / 2) * ‖f - f₀‖ ^ 2 + ψ (‖T f - T f₀‖ ^ 2)

/-- Definitional expansion of `InnerProductSpace.IsVariationalSourceCond`. -/
theorem isVariationalSourceCond_def (T : X → Y) (D : Set X) (f₀ : X) (ψ : ℝ → ℝ) :
    IsVariationalSourceCond T D f₀ ψ =
      (∀ f ∈ D, 2 * ⟪f₀, f₀ - f⟫_ℝ ≤ (1 / 2) * ‖f - f₀‖ ^ 2 + ψ (‖T f - T f₀‖ ^ 2)) :=
  rfl

/-- Characterization of `InnerProductSpace.IsVariationalSourceCond`. -/
@[simp, grind =]
theorem isVariationalSourceCond_iff {T : X → Y} {D : Set X} {f₀ : X} {ψ : ℝ → ℝ} :
    IsVariationalSourceCond T D f₀ ψ ↔
      ∀ f ∈ D, 2 * ⟪f₀, f₀ - f⟫_ℝ ≤ (1 / 2) * ‖f - f₀‖ ^ 2 + ψ (‖T f - T f₀‖ ^ 2) :=
  Iff.rfl

/-- Apply a variational source condition to an element `f ∈ D`. -/
theorem IsVariationalSourceCond.apply {T : X → Y} {D : Set X} {f₀ : X} {ψ : ℝ → ℝ}
    (h : IsVariationalSourceCond T D f₀ ψ) {f : X} (hf : f ∈ D) :
    2 * ⟪f₀, f₀ - f⟫_ℝ ≤ (1 / 2) * ‖f - f₀‖ ^ 2 + ψ (‖T f - T f₀‖ ^ 2) :=
  h f hf

/-- Pointwise dominance of `ψ₁ ≤ ψ₂` on `[0, ∞)` preserves `IsVariationalSourceCond`. -/
theorem IsVariationalSourceCond.mono {T : X → Y} {D : Set X} {f₀ : X} {ψ₁ ψ₂ : ℝ → ℝ}
    (h : IsVariationalSourceCond T D f₀ ψ₁) (hψ : ∀ t ≥ 0, ψ₁ t ≤ ψ₂ t) :
    IsVariationalSourceCond T D f₀ ψ₂ := fun f hf ↦ by
  have h1 := h.apply hf
  have h2 := hψ (‖T f - T f₀‖ ^ 2) (sq_nonneg _)
  linarith

/-- Restricting the feasible set `D' ⊆ D` preserves `IsVariationalSourceCond`. -/
theorem IsVariationalSourceCond.mono_domain {T : X → Y} {D D' : Set X} {f₀ : X} {ψ : ℝ → ℝ}
    (h : IsVariationalSourceCond T D f₀ ψ) (hD : D' ⊆ D) :
    IsVariationalSourceCond T D' f₀ ψ := fun _ hf ↦ h.apply (hD hf)

/-- Equivalent squared-norm form of `IsVariationalSourceCond`:
`‖f₀‖ ^ 2 - ‖f‖ ^ 2 + (1 / 2) * ‖f - f₀‖ ^ 2 ≤ ψ (‖T f - T f₀‖ ^ 2)`. -/
theorem isVariationalSourceCond_norm_sq_iff {T : X → Y} {D : Set X} {f₀ : X} {ψ : ℝ → ℝ} :
    IsVariationalSourceCond T D f₀ ψ ↔
      ∀ f ∈ D, ‖f₀‖ ^ 2 - ‖f‖ ^ 2 + (1 / 2) * ‖f - f₀‖ ^ 2 ≤ ψ (‖T f - T f₀‖ ^ 2) := by
  refine forall₂_congr fun f _ ↦ ?_
  have hid : ‖f - f₀‖ ^ 2 = ‖f‖ ^ 2 - ‖f₀‖ ^ 2 + 2 * ⟪f₀, f₀ - f⟫_ℝ := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  constructor <;> intro h <;> linarith

end VSC

end Predicates

/-! ### Infimum envelope index function `variationalSourceFn` -/

section VariationalSourceFn

/-- The infimum-envelope index function constructed from approximation errors `κ : ι → ℝ`,
stability constants `σ : ι → ℝ`, and constant `c : ℝ` over an index set `S : Set ι`:
`variationalSourceFn S c κ σ δ = 2 * sInf ((fun r ↦ (c + 1) ^ 2 * κ r ^ 2 + σ r * √δ) '' S)`. -/
def variationalSourceFn {ι : Type*} (S : Set ι) (c : ℝ) (κ σ : ι → ℝ) (δ : ℝ) : ℝ :=
  2 * sInf ((fun r ↦ (c + 1) ^ 2 * κ r ^ 2 + σ r * Real.sqrt δ) '' S)

/-- Definitional formula for `InnerProductSpace.variationalSourceFn`. -/
theorem variationalSourceFn_def {ι : Type*} (S : Set ι) (c : ℝ) (κ σ : ι → ℝ) (δ : ℝ) :
    variationalSourceFn S c κ σ δ =
      2 * sInf ((fun r ↦ (c + 1) ^ 2 * κ r ^ 2 + σ r * Real.sqrt δ) '' S) :=
  rfl

private lemma bddBelow_variationalSourceFn_image {ι : Type*} {S : Set ι} (c : ℝ)
    (κ : ι → ℝ) {σ : ι → ℝ} (hσ : ∀ r ∈ S, 0 ≤ σ r) (δ : ℝ) :
    BddBelow ((fun r ↦ (c + 1) ^ 2 * κ r ^ 2 + σ r * Real.sqrt δ) '' S) :=
  ⟨0, by
    rintro _ ⟨r, hr, rfl⟩
    exact add_nonneg (by positivity) (mul_nonneg (hσ r hr) (Real.sqrt_nonneg δ))⟩

/-- When `S` is nonempty and `σ` is nonnegative on `S`, `variationalSourceFn` is nonnegative. -/
theorem variationalSourceFn_nonneg {ι : Type*} {S : Set ι} (hS : S.Nonempty)
    {c : ℝ} {κ σ : ι → ℝ} (hσ : ∀ r ∈ S, 0 ≤ σ r) (δ : ℝ) :
    0 ≤ variationalSourceFn S c κ σ δ := by
  rw [variationalSourceFn_def]
  refine mul_nonneg zero_le_two (le_csInf (hS.image _) ?_)
  rintro _ ⟨r, hr, rfl⟩
  exact add_nonneg (by positivity) (mul_nonneg (hσ r hr) (Real.sqrt_nonneg δ))

/-- Upper bound on `variationalSourceFn` at any index `r ∈ S` when `σ` is nonnegative on `S`. -/
theorem variationalSourceFn_le {ι : Type*} {S : Set ι} {c : ℝ} {κ σ : ι → ℝ}
    (hσ : ∀ r' ∈ S, 0 ≤ σ r') {r : ι} (hr : r ∈ S) (δ : ℝ) :
    variationalSourceFn S c κ σ δ ≤ 2 * ((c + 1) ^ 2 * κ r ^ 2 + σ r * Real.sqrt δ) :=
  mul_le_mul_of_nonneg_left
    (csInf_le (bddBelow_variationalSourceFn_image c κ hσ δ) ⟨r, hr, rfl⟩) zero_le_two

/-- Evaluation of `variationalSourceFn` on a singleton index set `{r}`. -/
@[simp, grind =]
theorem variationalSourceFn_singleton {ι : Type*} (r : ι) (c : ℝ) (κ σ : ι → ℝ) (δ : ℝ) :
    variationalSourceFn {r} c κ σ δ = 2 * ((c + 1) ^ 2 * κ r ^ 2 + σ r * Real.sqrt δ) := by
  rw [variationalSourceFn_def, image_singleton, csInf_singleton]

/-- If `S` is nonempty, `κ` is nonnegative on `S`, and `sInf (κ '' S) = 0`, then
`variationalSourceFn S c κ σ 0 = 0`. -/
theorem variationalSourceFn_zero_eq_zero {ι : Type*} {S : Set ι} (hS : S.Nonempty)
    {c : ℝ} {κ σ : ι → ℝ} (hκ : ∀ r ∈ S, 0 ≤ κ r) (hκ_inf : sInf (κ '' S) = 0) :
    variationalSourceFn S c κ σ 0 = 0 := by
  rw [variationalSourceFn_def]
  suffices h0 : sInf ((fun r ↦ (c + 1) ^ 2 * κ r ^ 2 + σ r * Real.sqrt 0) '' S) = 0 by
    rw [h0, mul_zero]
  have hbdd0 : BddBelow ((fun r ↦ (c + 1) ^ 2 * κ r ^ 2 + σ r * Real.sqrt 0) '' S) :=
    ⟨0, by rintro _ ⟨r, _, rfl⟩; simp only [Real.sqrt_zero, mul_zero, add_zero]; positivity⟩
  refine le_antisymm ?_ (le_csInf (hS.image _) ?_)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let A : ℝ := (c + 1) ^ 2 + 1
    have hA : 0 < A := by positivity
    let η : ℝ := Real.sqrt (ε / A)
    have hκ_bdd : BddBelow (κ '' S) := ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact hκ r hr⟩
    obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_lt⟩ :=
      (csInf_lt_iff hκ_bdd (hS.image κ)).mp (hκ_inf.symm ▸ Real.sqrt_pos.mpr (div_pos hε hA))
    have hsq : κ r₀ ^ 2 ≤ ε / A := by
      calc κ r₀ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (hκ r₀ hr₀) hr₀_lt.le 2
        _ = ε / A := Real.sq_sqrt (div_nonneg hε.le hA.le)
    calc sInf ((fun r ↦ (c + 1) ^ 2 * κ r ^ 2 + σ r * Real.sqrt 0) '' S)
        ≤ (c + 1) ^ 2 * κ r₀ ^ 2 + σ r₀ * Real.sqrt 0 := csInf_le hbdd0 ⟨r₀, hr₀, rfl⟩
      _ = (c + 1) ^ 2 * κ r₀ ^ 2 := by simp
      _ ≤ A * (ε / A) := mul_le_mul (le_add_of_nonneg_right zero_le_one) hsq (sq_nonneg _) hA.le
      _ = ε := mul_div_cancel₀ ε hA.ne'
  · rintro _ ⟨r, _, rfl⟩; simp only [Real.sqrt_zero, mul_zero, add_zero]; positivity

/-- When `S` is nonempty and `σ` is nonnegative on `S`, `variationalSourceFn S c κ σ` is
monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_variationalSourceFn {ι : Type*} {S : Set ι} (hS : S.Nonempty)
    {c : ℝ} {κ σ : ι → ℝ} (hσ : ∀ r ∈ S, 0 ≤ σ r) :
    MonotoneOn (variationalSourceFn S c κ σ) (Ici 0) := by
  intro δ₁ _ δ₂ _ hδ
  rw [variationalSourceFn_def, variationalSourceFn_def]
  refine mul_le_mul_of_nonneg_left (le_csInf (hS.image _) ?_) zero_le_two
  rintro _ ⟨r, hr, rfl⟩
  refine (csInf_le (bddBelow_variationalSourceFn_image c κ hσ δ₁) ⟨r, hr, rfl⟩).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ) (hσ r hr))

/-- When `S` is nonempty and `σ` is nonnegative on `S`, `variationalSourceFn S c κ σ` is
concave on `[0, ∞)`. -/
theorem concaveOn_variationalSourceFn {ι : Type*} {S : Set ι} (hS : S.Nonempty)
    {c : ℝ} {κ σ : ι → ℝ} (hσ : ∀ r ∈ S, 0 ≤ σ r) :
    ConcaveOn ℝ (Ici 0) (variationalSourceFn S c κ σ) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [variationalSourceFn_def, smul_eq_mul]
  rw [mul_left_comm a 2, mul_left_comm b 2, ← mul_add, mul_le_mul_iff_right₀ two_pos]
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨r, hr, rfl⟩
  have hx_le := csInf_le (bddBelow_variationalSourceFn_image c κ hσ x) ⟨r, hr, rfl⟩
  have hy_le := csInf_le (bddBelow_variationalSourceFn_image c κ hσ y) ⟨r, hr, rfl⟩
  have hsqrt : a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
    simpa only [smul_eq_mul] using Real.strictConcaveOn_sqrt.concaveOn.2 hx hy ha hb hab
  calc a * sInf ((fun r' ↦ (c + 1) ^ 2 * κ r' ^ 2 + σ r' * Real.sqrt x) '' S) +
        b * sInf ((fun r' ↦ (c + 1) ^ 2 * κ r' ^ 2 + σ r' * Real.sqrt y) '' S)
      ≤ a * ((c + 1) ^ 2 * κ r ^ 2 + σ r * Real.sqrt x) +
          b * ((c + 1) ^ 2 * κ r ^ 2 + σ r * Real.sqrt y) :=
        add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)
    _ = (a + b) * ((c + 1) ^ 2 * κ r ^ 2) + σ r * (a * Real.sqrt x + b * Real.sqrt y) := by ring
    _ ≤ (c + 1) ^ 2 * κ r ^ 2 + σ r * Real.sqrt (a * x + b * y) := by
        rw [hab, one_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt (hσ r hr))

/-- When `S` is nonempty, `κ` and `σ` are nonnegative on `S`, and `sInf (κ '' S) = 0`,
`variationalSourceFn S c κ σ` is continuous on `[0, ∞)`. -/
theorem continuousOn_variationalSourceFn {ι : Type*} {S : Set ι} (hS : S.Nonempty)
    {c : ℝ} {κ σ : ι → ℝ} (hκ : ∀ r ∈ S, 0 ≤ κ r) (hσ : ∀ r ∈ S, 0 ≤ σ r)
    (hκ_inf : sInf (κ '' S) = 0) :
    ContinuousOn (variationalSourceFn S c κ σ) (Ici 0) := by
  have hconc := concaveOn_variationalSourceFn (c := c) (κ := κ) hS hσ
  have hcont_Ioi : ContinuousOn (variationalSourceFn S c κ σ) (Ioi 0) :=
    (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi
  intro δ hδ
  rcases eq_or_lt_of_le (mem_Ici.mp hδ) with rfl | hδ_pos
  · rw [ContinuousWithinAt, variationalSourceFn_zero_eq_zero hS hκ hκ_inf, Metric.tendsto_nhds]
    intro ε hε
    let A : ℝ := 2 * (c + 1) ^ 2 + 1
    have hA : 0 < A := by positivity
    let η : ℝ := Real.sqrt ((ε / 2) / A)
    have hκ_bdd : BddBelow (κ '' S) := ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact hκ r hr⟩
    obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_lt⟩ :=
      (csInf_lt_iff hκ_bdd (hS.image κ)).mp
        (hκ_inf.symm ▸ Real.sqrt_pos.mpr (div_pos (half_pos hε) hA))
    have hκ_term : 2 * (c + 1) ^ 2 * κ r₀ ^ 2 ≤ ε / 2 := by
      have hsq : κ r₀ ^ 2 ≤ (ε / 2) / A := by
        calc κ r₀ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (hκ r₀ hr₀) hr₀_lt.le 2
          _ = (ε / 2) / A := Real.sq_sqrt (div_nonneg (half_pos hε).le hA.le)
      calc 2 * (c + 1) ^ 2 * κ r₀ ^ 2
          ≤ A * ((ε / 2) / A) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) hsq (sq_nonneg _) hA.le
        _ = ε / 2 := mul_div_cancel₀ (ε / 2) hA.ne'
    let M : ℝ := 2 * σ r₀ + 1
    have hM : 0 < M := by have := hσ r₀ hr₀; positivity
    rw [eventually_nhdsWithin_iff]
    refine (eventually_lt_nhds (sq_pos_of_pos (div_pos (half_pos hε) hM))).mono fun t ht _ ↦ ?_
    have hnn := variationalSourceFn_nonneg (c := c) (κ := κ) hS hσ t
    have hrt : Real.sqrt t < (ε / 2) / M := (Real.sqrt_lt' (div_pos (half_pos hε) hM)).mpr ht
    have hσ_term : 2 * σ r₀ * Real.sqrt t < ε / 2 := by
      calc 2 * σ r₀ * Real.sqrt t
          ≤ M * Real.sqrt t :=
            mul_le_mul_of_nonneg_right (by linarith [hσ r₀ hr₀]) (Real.sqrt_nonneg t)
        _ < M * ((ε / 2) / M) := mul_lt_mul_of_pos_left hrt hM
        _ = ε / 2 := mul_div_cancel₀ (ε / 2) hM.ne'
    have hup : variationalSourceFn S c κ σ t < ε := by
      calc variationalSourceFn S c κ σ t
          ≤ 2 * ((c + 1) ^ 2 * κ r₀ ^ 2 + σ r₀ * Real.sqrt t) :=
            variationalSourceFn_le hσ hr₀ t
        _ = 2 * (c + 1) ^ 2 * κ r₀ ^ 2 + 2 * σ r₀ * Real.sqrt t := by ring
        _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hκ_term hσ_term
        _ = ε := add_halves ε
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  · exact (hcont_Ioi.continuousAt (isOpen_Ioi.mem_nhds hδ_pos)).continuousWithinAt

/-- Under `S.Nonempty`, nonnegativity of `κ` and `σ`, and `sInf (κ '' S) = 0`,
`variationalSourceFn S c κ σ` is an index function. -/
theorem isIndexFunction_variationalSourceFn {ι : Type*} {S : Set ι} (hS : S.Nonempty)
    {c : ℝ} {κ σ : ι → ℝ} (hκ : ∀ r ∈ S, 0 ≤ κ r) (hσ : ∀ r ∈ S, 0 ≤ σ r)
    (hκ_inf : sInf (κ '' S) = 0) :
    IsIndexFunction (variationalSourceFn S c κ σ) :=
  ⟨continuousOn_variationalSourceFn hS hκ hσ hκ_inf,
    monotoneOn_variationalSourceFn hS hσ,
    variationalSourceFn_zero_eq_zero hS hκ hκ_inf⟩

/-- Under `S.Nonempty`, nonnegativity of `κ` and `σ`, and `sInf (κ '' S) = 0`,
`variationalSourceFn S c κ σ` is a concave index function. -/
theorem isConcaveIndexFunction_variationalSourceFn {ι : Type*} {S : Set ι} (hS : S.Nonempty)
    {c : ℝ} {κ σ : ι → ℝ} (hκ : ∀ r ∈ S, 0 ≤ κ r) (hσ : ∀ r ∈ S, 0 ≤ σ r)
    (hκ_inf : sInf (κ '' S) = 0) :
    IsConcaveIndexFunction (variationalSourceFn S c κ σ) :=
  ⟨isIndexFunction_variationalSourceFn hS hκ hσ hκ_inf,
    concaveOn_variationalSourceFn hS hσ⟩

end VariationalSourceFn

/-! ### Hohage--Weidling projection characterization -/

section ProjectionCharacterization

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [SeminormedAddCommGroup Y]

/-- **Hohage--Weidling projection characterization of variational source conditions.**
Given a nonempty index set `S`, symmetric bounded linear operators `P r : X →L[ℝ] X` (`r ∈ S`),
constants `c ≥ 0`, `κ, σ ≥ 0` satisfying `(C₁): ‖f₀ - P r f₀‖ ≤ κ r` and
`(C₂): ⟪f₀, P r (f₀ - f)⟫_ℝ ≤ σ r * ‖T f₀ - T f‖ + c * κ r * ‖f₀ - f‖` whenever `f ∈ D` and
`‖f - f₀‖ ≤ 4 * ‖f₀‖`, the reference point `f₀` satisfies the variational source condition with
index-type function `variationalSourceFn S c κ σ`. -/
theorem isVariationalSourceCond_of_proj {ι : Type*} (T : X → Y) (D : Set X) (f₀ : X)
    (S : Set ι) (hS : S.Nonempty) (P : ι → (X →L[ℝ] X))
    (hPsymm : ∀ r ∈ S, ∀ x y, ⟪P r x, y⟫_ℝ = ⟪x, P r y⟫_ℝ)
    (c : ℝ) (hc : 0 ≤ c) (κ σ : ι → ℝ) (hκ : ∀ r ∈ S, 0 ≤ κ r) (hσ : ∀ r ∈ S, 0 ≤ σ r)
    (hC1 : ∀ r ∈ S, ‖f₀ - P r f₀‖ ≤ κ r)
    (hC2 : ∀ r ∈ S, ∀ f ∈ D, ‖f - f₀‖ ≤ 4 * ‖f₀‖ →
      ⟪f₀, P r (f₀ - f)⟫_ℝ ≤ σ r * ‖T f₀ - T f‖ + c * κ r * ‖f₀ - f‖) :
    IsVariationalSourceCond T D f₀ (variationalSourceFn S c κ σ) := by
  intro f hf
  by_cases hball : ‖f - f₀‖ ≤ 4 * ‖f₀‖
  · suffices hinf : 2 * ⟪f₀, f₀ - f⟫_ℝ - (1 / 2) * ‖f - f₀‖ ^ 2 ≤
        variationalSourceFn S c κ σ (‖T f - T f₀‖ ^ 2) by linarith
    rw [variationalSourceFn_def, ← div_le_iff₀' two_pos]
    refine le_csInf (hS.image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hsplit : ⟪f₀, f₀ - f⟫_ℝ = ⟪f₀ - P r f₀, f₀ - f⟫_ℝ + ⟪f₀, P r (f₀ - f)⟫_ℝ := by
      rw [inner_sub_left, hPsymm r hr f₀ (f₀ - f)]; ring
    have h1 : ⟪f₀ - P r f₀, f₀ - f⟫_ℝ ≤ κ r * ‖f₀ - f‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC1 r hr) (norm_nonneg _))
    have h2 := hC2 r hr f hf hball
    have hcomb : ⟪f₀, f₀ - f⟫_ℝ ≤ σ r * ‖T f - T f₀‖ + (c + 1) * κ r * ‖f - f₀‖ := by
      rw [norm_sub_rev (T f) (T f₀), norm_sub_rev f f₀]
      have : (c + 1) * κ r * ‖f₀ - f‖ = c * κ r * ‖f₀ - f‖ + κ r * ‖f₀ - f‖ := by ring
      linarith
    have hyoung : 2 * (c + 1) * κ r * ‖f - f₀‖ ≤
        (1 / 2) * ‖f - f₀‖ ^ 2 + 2 * (c + 1) ^ 2 * κ r ^ 2 := by
      have hsq : 0 ≤ (1 / 2 : ℝ) * (‖f - f₀‖ - 2 * (c + 1) * κ r) ^ 2 := by positivity
      linarith
    have hκc : 0 ≤ (c + 1) * κ r := mul_nonneg (by linarith) (hκ r hr)
    rw [Real.sqrt_sq (norm_nonneg _)]
    linarith [hκc]
  · have hlt : 4 * ‖f₀‖ < ‖f - f₀‖ := lt_of_not_ge hball
    have hcs : 2 * ⟪f₀, f₀ - f⟫_ℝ ≤ 2 * ‖f₀‖ * ‖f - f₀‖ := by
      rw [norm_sub_rev f f₀]
      linarith [real_inner_le_norm f₀ (f₀ - f)]
    have hquad : 2 * ‖f₀‖ * ‖f - f₀‖ ≤ (1 / 2) * ‖f - f₀‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show 2 * ‖f₀‖ ≤ (1 / 2) * ‖f - f₀‖ by linarith)
        (norm_nonneg (f - f₀))
      linarith
    linarith [variationalSourceFn_nonneg (c := c) (κ := κ) hS hσ (‖T f - T f₀‖ ^ 2)]

private lemma norm_apply_le_of_symmetric_idempotent (P : X →L[ℝ] X)
    (hPsymm : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) (hPidem : ∀ x, P (P x) = P x) (x : X) :
    ‖P x‖ ≤ ‖x‖ := by
  by_cases hPx : ‖P x‖ = 0
  · rw [hPx]; exact norm_nonneg x
  · have hpos : 0 < ‖P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hPx)
    have hsq : ‖P x‖ * ‖P x‖ ≤ ‖x‖ * ‖P x‖ := by
      calc ‖P x‖ * ‖P x‖ = ⟪P x, P x⟫_ℝ := by rw [← sq, real_inner_self_eq_norm_sq]
        _ = ⟪x, P (P x)⟫_ℝ := hPsymm x (P x)
        _ = ⟪x, P x⟫_ℝ := by rw [hPidem x]
        _ ≤ ‖x‖ * ‖P x‖ := real_inner_le_norm x (P x)
    exact le_of_mul_le_mul_right hsq hpos

/-- **Norm-bound specialization of the Hohage--Weidling projection characterization.**
If each `P r` (`r ∈ S`) is symmetric and idempotent and satisfies
`‖P r (f₀ - f)‖ ≤ σ₀ r * ‖T f₀ - T f‖` for all `f ∈ D` with `‖f - f₀‖ ≤ 4 * ‖f₀‖`, then `f₀`
satisfies the variational source condition with `variationalSourceFn S 0 κ (fun r ↦ ‖f₀‖ * σ₀ r)`.
-/
theorem isVariationalSourceCond_of_proj_norm {ι : Type*} (T : X → Y) (D : Set X) (f₀ : X)
    (S : Set ι) (hS : S.Nonempty) (P : ι → (X →L[ℝ] X))
    (hPsymm : ∀ r ∈ S, ∀ x y, ⟪P r x, y⟫_ℝ = ⟪x, P r y⟫_ℝ)
    (hPidem : ∀ r ∈ S, ∀ x, P r (P r x) = P r x)
    (κ σ₀ : ι → ℝ) (hκ : ∀ r ∈ S, 0 ≤ κ r) (hσ₀ : ∀ r ∈ S, 0 ≤ σ₀ r)
    (hC1 : ∀ r ∈ S, ‖f₀ - P r f₀‖ ≤ κ r)
    (hC2 : ∀ r ∈ S, ∀ f ∈ D, ‖f - f₀‖ ≤ 4 * ‖f₀‖ → ‖P r (f₀ - f)‖ ≤ σ₀ r * ‖T f₀ - T f‖) :
    IsVariationalSourceCond T D f₀ (variationalSourceFn S 0 κ (fun r ↦ ‖f₀‖ * σ₀ r)) := by
  refine isVariationalSourceCond_of_proj T D f₀ S hS P hPsymm 0 le_rfl κ
    (fun r ↦ ‖f₀‖ * σ₀ r) hκ (fun r hr ↦ mul_nonneg (norm_nonneg f₀) (hσ₀ r hr)) hC1 ?_
  intro r hr f hf hball
  have hPnorm := norm_apply_le_of_symmetric_idempotent (P r) (hPsymm r hr) (hPidem r hr) f₀
  calc ⟪f₀, P r (f₀ - f)⟫_ℝ
      = ⟪f₀, P r (P r (f₀ - f))⟫_ℝ := by rw [hPidem r hr (f₀ - f)]
    _ = ⟪P r f₀, P r (f₀ - f)⟫_ℝ := (hPsymm r hr f₀ (P r (f₀ - f))).symm
    _ ≤ ‖P r f₀‖ * ‖P r (f₀ - f)‖ := real_inner_le_norm _ _
    _ ≤ ‖f₀‖ * (σ₀ r * ‖T f₀ - T f‖) :=
        mul_le_mul hPnorm (hC2 r hr f hf hball) (norm_nonneg _) (norm_nonneg f₀)
    _ = ‖f₀‖ * σ₀ r * ‖T f₀ - T f‖ + 0 * κ r * ‖f₀ - f‖ := by ring

/-- **Closed-submodule specialization of the Hohage--Weidling projection characterization.**
Given a family of complete submodules `W : ι → Submodule ℝ X`, applying
`isVariationalSourceCond_of_proj_norm` to the orthogonal projections `(W r).starProjection`
yields a variational source condition on `D`. -/
theorem isVariationalSourceCond_of_submodule {ι : Type*} (T : X → Y) (D : Set X) (f₀ : X)
    (S : Set ι) (hS : S.Nonempty) (W : ι → Submodule ℝ X) [∀ r, CompleteSpace (W r)]
    (κ σ₀ : ι → ℝ) (hκ : ∀ r ∈ S, 0 ≤ κ r) (hσ₀ : ∀ r ∈ S, 0 ≤ σ₀ r)
    (hC1 : ∀ r ∈ S, ‖f₀ - (W r).starProjection f₀‖ ≤ κ r)
    (hC2 : ∀ r ∈ S, ∀ f ∈ D, ‖f - f₀‖ ≤ 4 * ‖f₀‖ →
      ‖(W r).starProjection (f₀ - f)‖ ≤ σ₀ r * ‖T f₀ - T f‖) :
    IsVariationalSourceCond T D f₀ (variationalSourceFn S 0 κ (fun r ↦ ‖f₀‖ * σ₀ r)) :=
  isVariationalSourceCond_of_proj_norm T D f₀ S hS (fun r ↦ (W r).starProjection)
    (fun r _ x y ↦ (W r).starProjection_isSymmetric x y)
    (fun r _ x ↦ by
      simpa using ContinuousLinearMap.ext_iff.mp (W r).isIdempotentElem_starProjection x)
    κ σ₀ hκ hσ₀ hC1 hC2

end ProjectionCharacterization

/-! ### Tikhonov regularization error rates under variational source conditions -/

section TikhonovRates

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [SeminormedAddCommGroup Y]

/-- **Squared error bound for Tikhonov minimization under a variational source condition.**
If `f₀ ∈ D` is the true solution, `fα ∈ D` minimizes `f ↦ ‖T f - yδ‖ ^ 2 + α * ‖f‖ ^ 2` over
`D` with `α > 0`, `‖T f₀ - yδ‖ ≤ δ` with `δ ≥ 0`, `f₀` satisfies `IsVariationalSourceCond T D f₀ ψ`,
and `α` satisfies `∀ s ≥ 0, α * ψ s - s / 2 ≤ α * ψ (4 * δ ^ 2) - 2 * δ ^ 2`, then
`‖fα - f₀‖ ^ 2 ≤ 2 * ψ (4 * δ ^ 2)`. -/
theorem norm_sub_sq_le_of_isMinOn_isVariationalSourceCond (T : X → Y) (D : Set X)
    {f₀ fα : X} {yδ : Y} {ψ : ℝ → ℝ} {α δ : ℝ}
    (hf₀ : f₀ ∈ D) (hfα : fα ∈ D) (hα : 0 < α) (hδ : 0 ≤ δ)
    (hnoise : ‖T f₀ - yδ‖ ≤ δ) (hVSC : IsVariationalSourceCond T D f₀ ψ)
    (hmin : IsMinOn (fun f ↦ ‖T f - yδ‖ ^ 2 + α * ‖f‖ ^ 2) D fα)
    (hYF : ∀ s ≥ 0, α * ψ s - s / 2 ≤ α * ψ (4 * δ ^ 2) - 2 * δ ^ 2) :
    ‖fα - f₀‖ ^ 2 ≤ 2 * ψ (4 * δ ^ 2) := by
  have hopt : ‖T fα - yδ‖ ^ 2 + α * ‖fα‖ ^ 2 ≤ ‖T f₀ - yδ‖ ^ 2 + α * ‖f₀‖ ^ 2 := hmin hf₀
  have hvsc := isVariationalSourceCond_norm_sq_iff.mp hVSC fα hfα
  have h1 : α * ‖f₀‖ ^ 2 - α * ‖fα‖ ^ 2 + (α / 2) * ‖fα - f₀‖ ^ 2 ≤
      α * ψ (‖T fα - T f₀‖ ^ 2) := by
    calc α * ‖f₀‖ ^ 2 - α * ‖fα‖ ^ 2 + (α / 2) * ‖fα - f₀‖ ^ 2
        = α * (‖f₀‖ ^ 2 - ‖fα‖ ^ 2 + (1 / 2) * ‖fα - f₀‖ ^ 2) := by ring
      _ ≤ α * ψ (‖T fα - T f₀‖ ^ 2) := mul_le_mul_of_nonneg_left hvsc hα.le
  have hnoise_sq : ‖T f₀ - yδ‖ ^ 2 ≤ δ ^ 2 := by nlinarith [norm_nonneg (T f₀ - yδ), hδ]
  have htri : ‖T fα - T f₀‖ ≤ ‖T fα - yδ‖ + ‖T f₀ - yδ‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (T fα - yδ) (T f₀ - yδ)
  have htri_sq : ‖T fα - T f₀‖ ^ 2 / 2 ≤ ‖T fα - yδ‖ ^ 2 + δ ^ 2 := by
    nlinarith [norm_nonneg (T fα - T f₀), norm_nonneg (T fα - yδ), norm_nonneg (T f₀ - yδ),
      sq_nonneg (‖T fα - yδ‖ - ‖T f₀ - yδ‖)]
  have hYF_s := hYF (‖T fα - T f₀‖ ^ 2) (sq_nonneg _)
  have hhalf : (α / 2) * ‖fα - f₀‖ ^ 2 ≤ α * ψ (4 * δ ^ 2) := by linarith
  have hdiv : α * ‖fα - f₀‖ ^ 2 ≤ α * (2 * ψ (4 * δ ^ 2)) := by linarith
  exact le_of_mul_le_mul_left hdiv hα

/-- **Norm error bound for Tikhonov minimization under a variational source condition.** -/
theorem norm_sub_le_of_isMinOn_isVariationalSourceCond (T : X → Y) (D : Set X)
    {f₀ fα : X} {yδ : Y} {ψ : ℝ → ℝ} {α δ : ℝ}
    (hf₀ : f₀ ∈ D) (hfα : fα ∈ D) (hα : 0 < α) (hδ : 0 ≤ δ)
    (hnoise : ‖T f₀ - yδ‖ ≤ δ) (hVSC : IsVariationalSourceCond T D f₀ ψ)
    (hmin : IsMinOn (fun f ↦ ‖T f - yδ‖ ^ 2 + α * ‖f‖ ^ 2) D fα)
    (hYF : ∀ s ≥ 0, α * ψ s - s / 2 ≤ α * ψ (4 * δ ^ 2) - 2 * δ ^ 2) :
    ‖fα - f₀‖ ≤ Real.sqrt (2 * ψ (4 * δ ^ 2)) :=
  Real.le_sqrt_of_sq_le
    (norm_sub_sq_le_of_isMinOn_isVariationalSourceCond T D hf₀ hfα hα hδ hnoise hVSC hmin hYF)

private lemma concaveOn_tangent_le {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) ψ)
    {x₀ d : ℝ} (hx₀ : 0 ≤ x₀) (hderiv : HasDerivAt ψ d x₀) {s : ℝ} (hs : 0 ≤ s) :
    ψ s - ψ x₀ ≤ d * (s - x₀) := by
  have hconv : ConvexOn ℝ (Ici 0) (-ψ) := hconc.neg
  have hderiv' : HasDerivAt (-ψ) (-d) x₀ := hderiv.neg
  rcases lt_trichotomy s x₀ with hlt | rfl | hgt
  · have hslope := hconv.slope_le_of_hasDerivAt hs hx₀ hlt hderiv'
    rw [slope_def_field, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, div_le_iff₀ (sub_pos.mpr hlt)]
      at hslope
    linarith
  · simp
  · have hslope := hconv.le_slope_of_hasDerivAt hx₀ hs hgt hderiv'
    rw [slope_def_field, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, le_div_iff₀ (sub_pos.mpr hgt)]
      at hslope
    linarith

/-- **Existence of an order-optimal regularization parameter via concave differentiation.**
When `ψ` is concave on `[0, ∞)` and differentiable at `4 * δ ^ 2` with derivative `d > 0`,
setting `α = 1 / (2 * d)` gives `‖fα - f₀‖ ≤ Real.sqrt (2 * ψ (4 * δ ^ 2))` for every
Tikhonov minimizer `fα ∈ D`. -/
theorem exists_alpha_norm_sub_le_of_hasDerivAt (T : X → Y) (D : Set X)
    {f₀ : X} {yδ : Y} {ψ : ℝ → ℝ} {δ d : ℝ}
    (hf₀ : f₀ ∈ D) (hδ : 0 ≤ δ) (hnoise : ‖T f₀ - yδ‖ ≤ δ)
    (hVSC : IsVariationalSourceCond T D f₀ ψ) (hconc : ConcaveOn ℝ (Ici 0) ψ)
    (hderiv : HasDerivAt ψ d (4 * δ ^ 2)) (hd : 0 < d) :
    ∃ α > 0, ∀ fα ∈ D, IsMinOn (fun f ↦ ‖T f - yδ‖ ^ 2 + α * ‖f‖ ^ 2) D fα →
      ‖fα - f₀‖ ≤ Real.sqrt (2 * ψ (4 * δ ^ 2)) := by
  refine ⟨1 / (2 * d), by positivity, fun fα hfα hmin ↦ ?_⟩
  refine norm_sub_le_of_isMinOn_isVariationalSourceCond T D hf₀ hfα
    (by positivity) hδ hnoise hVSC hmin fun s hs ↦ ?_
  have hmul := mul_le_mul_of_nonneg_left (concaveOn_tangent_le hconc (by positivity) hderiv hs)
    (show (0 : ℝ) ≤ 1 / (2 * d) by positivity)
  have hsimp : (1 / (2 * d)) * (d * (s - 4 * δ ^ 2)) = s / 2 - 2 * δ ^ 2 := by
    field_simp [hd.ne']; ring
  linarith

end TikhonovRates

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-! #### Infinite-dimensional witness on `ℓ²(ℕ, ℝ)` -/

/-- Reference element `f₀ n = 2⁻ⁿ` in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def geomDecaySeqLp2 : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ (2 : ℝ)⁻¹ ^ n, show Memℓp (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) 2 from by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4⁻¹)
      (by norm_num : (4 : ℝ)⁻¹ < 1)).congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_two, ← pow_mul, mul_comm n 2,
      pow_mul]
    norm_num⟩

/-- Coordinate evaluation of `geomDecaySeqLp2`. -/
@[simp, grind =]
theorem geomDecaySeqLp2_apply (n : ℕ) : geomDecaySeqLp2 n = (2 : ℝ)⁻¹ ^ n :=
  rfl

/-- `geomDecaySeqLp2` is nonzero. -/
theorem geomDecaySeqLp2_ne_zero : geomDecaySeqLp2 ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0) h0
  simp at h

/-- Compact diagonal operator `T x n = (n + 1)⁻¹ * x n` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def invSuccDiagLp2 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ (n + 1 : ℝ)⁻¹ * x n,
        (lp.memℓp x).mono' fun n ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_right
            (inv_le_one_of_one_le₀ (by linarith)) (abs_nonneg _)).trans_eq (one_mul _)⟩
      map_add' := fun x y ↦ by rw [lp.ext_iff]; funext n; exact mul_add _ _ _
      map_smul' := fun c x ↦ by rw [lp.ext_iff]; funext n; exact mul_left_comm _ _ _ }
    1 fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (lp.summable_inner _ _) (lp.summable_inner x x)
      simp only [RCLike.inner_apply, conj_trivial]
      change ((n + 1 : ℝ)⁻¹ * x n) * ((n + 1 : ℝ)⁻¹ * x n) ≤ x n * x n
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hsq : ((n : ℝ) + 1)⁻¹ ^ 2 ≤ 1 := by
        nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity]
      nlinarith [sq_nonneg (x n)]

/-- Coordinate evaluation of `invSuccDiagLp2`. -/
@[simp, grind =]
theorem invSuccDiagLp2_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    invSuccDiagLp2 x n = (n + 1 : ℝ)⁻¹ * x n :=
  rfl

/-- `invSuccDiagLp2` is nonzero and injective. -/
theorem invSuccDiagLp2_ne_zero_and_injective :
    invSuccDiagLp2 ≠ 0 ∧ Function.Injective invSuccDiagLp2 := by
  refine ⟨fun h0 ↦ ?_, fun x y hxy ↦ ?_⟩
  · have h := congrArg (fun T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 ↦
      T geomDecaySeqLp2 0) h0
    simp at h
  · ext n
    have hn := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z n) hxy
    simp only [invSuccDiagLp2_apply] at hn
    exact mul_left_cancel₀ (inv_ne_zero (by positivity : (n + 1 : ℝ) ≠ 0)) hn

/-- Orthogonal projection onto coordinates `< N` in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def cutoffProjLp2 (N : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ if n < N then x n else 0,
        (lp.memℓp x).mono' fun n ↦ by by_cases hn : n < N <;> simp [hn]⟩
      map_add' := fun x y ↦ by
        rw [lp.ext_iff]; funext n
        change (if n < N then x n + y n else 0) =
          (if n < N then x n else 0) + (if n < N then y n else 0)
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        rw [lp.ext_iff]; funext n
        change (if n < N then c * x n else 0) = c * (if n < N then x n else 0)
        split_ifs <;> simp }
    1 fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (lp.summable_inner _ _) (lp.summable_inner x x)
      simp only [RCLike.inner_apply, conj_trivial]
      change (if n < N then x n else 0) * (if n < N then x n else 0) ≤ x n * x n
      by_cases hn : n < N
      · simp [hn]
      · simp [hn, mul_self_nonneg]

/-- Coordinate evaluation of `cutoffProjLp2`. -/
@[simp, grind =]
theorem cutoffProjLp2_apply (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    cutoffProjLp2 N x n = if n < N then x n else 0 :=
  rfl

/-- `cutoffProjLp2 N` is symmetric on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isSymmetric_cutoffProjLp2 (N : ℕ) (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪cutoffProjLp2 N x, y⟫_ℝ = ⟪x, cutoffProjLp2 N y⟫_ℝ := by
  simp only [lp.inner_eq_tsum, RCLike.inner_apply, conj_trivial, cutoffProjLp2_apply]
  exact tsum_congr fun n ↦ by split_ifs <;> ring

/-- `cutoffProjLp2 N` is idempotent on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem cutoffProjLp2_idem (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    cutoffProjLp2 N (cutoffProjLp2 N x) = cutoffProjLp2 N x := by
  rw [lp.ext_iff]; funext n
  change (if n < N then (if n < N then x n else 0) else 0) = if n < N then x n else 0
  split_ifs <;> rfl

/-- Condition `(C₁)` bound for `geomDecaySeqLp2` under `cutoffProjLp2 N`. -/
theorem norm_sub_cutoffProjLp2_geomDecaySeqLp2_le (N : ℕ) :
    ‖geomDecaySeqLp2 - cutoffProjLp2 N geomDecaySeqLp2‖ ≤ 2 * (2 : ℝ)⁻¹ ^ N := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  let g : ℕ → ℝ := fun n ↦ if N ≤ n then ((4 : ℝ)⁻¹) ^ n else 0
  have hterm : ∀ n : ℕ,
      ⟪(geomDecaySeqLp2 - cutoffProjLp2 N geomDecaySeqLp2) n,
        (geomDecaySeqLp2 - cutoffProjLp2 N geomDecaySeqLp2) n⟫_ℝ = g n := fun n ↦ by
    simp only [g, lp.coeFn_sub, Pi.sub_apply, geomDecaySeqLp2_apply, cutoffProjLp2_apply,
      RCLike.inner_apply, conj_trivial]
    by_cases hn : n < N
    · simp [hn, not_le_of_gt hn]
    · simp only [hn, ↓reduceIte, sub_zero, Nat.le_of_not_lt hn]
      rw [← pow_two, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  simp_rw [hterm]
  have hg_sum : Summable g :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4⁻¹)
      (by norm_num : (4 : ℝ)⁻¹ < 1)).of_nonneg_of_le
      (fun n ↦ by dsimp [g]; split_ifs <;> positivity)
      (fun n ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; positivity])
  have hsplit := hg_sum.sum_add_tsum_nat_add N
  have hhead : ∑ i ∈ Finset.range N, g i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [g, not_le_of_gt (Finset.mem_range.mp hi)]
  have htail : (∑' k : ℕ, g (k + N)) = ((4 : ℝ)⁻¹) ^ N * (4 / 3) := by
    have heq : (fun k : ℕ ↦ g (k + N)) = fun k : ℕ ↦ ((4 : ℝ)⁻¹) ^ N * ((4 : ℝ)⁻¹) ^ k := by
      ext k; simp [g, show N ≤ k + N by omega, pow_add, mul_comm]
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hpow : (2 * (2 : ℝ)⁻¹ ^ N) ^ 2 = 4 * ((4 : ℝ)⁻¹) ^ N := by
    rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul]; norm_num
  have htsum : ∑' n, g n = ((4 : ℝ)⁻¹) ^ N * (4 / 3) := by linarith
  rw [htsum, hpow]
  have h4N : 0 ≤ ((4 : ℝ)⁻¹) ^ N := by positivity
  linarith

/-- Condition `(C₂)` norm bound for `cutoffProjLp2 N` and `invSuccDiagLp2`. -/
theorem norm_cutoffProjLp2_sub_le_invSuccDiagLp2 (N : ℕ) (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖cutoffProjLp2 N (geomDecaySeqLp2 - f)‖ ≤
      (N : ℝ) * ‖invSuccDiagLp2 geomDecaySeqLp2 - invSuccDiagLp2 f‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (lp.summable_inner _ _)
    ((lp.summable_inner _ _).mul_left ((N : ℝ) ^ 2))
  simp only [RCLike.inner_apply, conj_trivial, cutoffProjLp2_apply, lp.coeFn_sub, Pi.sub_apply,
    invSuccDiagLp2_apply]
  by_cases hn : n < N
  · simp only [hn, ↓reduceIte]
    have hn1 : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    have hmul : (geomDecaySeqLp2 n - f n) =
        ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * geomDecaySeqLp2 n - ((n : ℝ) + 1)⁻¹ * f n) := by
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    rw [hmul, mul_mul_mul_comm]
    have hsq1 : ((n : ℝ) + 1) * ((n : ℝ) + 1) ≤ (N : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (((n : ℝ) + 1)⁻¹ * geomDecaySeqLp2 n - ((n : ℝ) + 1)⁻¹ * f n)]
  · simp only [hn, ↓reduceIte, mul_zero]
    exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)

private lemma not_finiteDimensional_lp2 :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let d := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  let v : Fin (d + 1) → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦ lp.single 2 i.1 (1 : ℝ)
  have hortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [v, lp.inner_single_left, lp.coeFn_single, RCLike.inner_apply, conj_trivial]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Pi.single_eq_of_ne (Fin.val_ne_of_ne hij)]
  have hcard : Fintype.card (Fin (d + 1)) ≤ d :=
    hortho.linearIndependent.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

/-- **Infinite-dimensional non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2`.** -/
theorem invSuccDiagLp2_variationalSource_witness :
    let κ : ℕ → ℝ := fun N ↦ 2 * (2 : ℝ)⁻¹ ^ N
    let σ : ℕ → ℝ := fun N ↦ ‖geomDecaySeqLp2‖ * (N : ℝ)
    let ψ : ℝ → ℝ := variationalSourceFn Set.univ 0 κ σ
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      invSuccDiagLp2 ≠ 0 ∧ Function.Injective invSuccDiagLp2 ∧
      geomDecaySeqLp2 ≠ 0 ∧ IsConcaveIndexFunction ψ ∧
      IsVariationalSourceCond invSuccDiagLp2 Set.univ geomDecaySeqLp2 ψ := by
  intro κ σ ψ
  have hκ : ∀ N ∈ (Set.univ : Set ℕ), 0 ≤ κ N := fun N _ ↦ by dsimp [κ]; positivity
  have hσ₀ : ∀ N ∈ (Set.univ : Set ℕ), 0 ≤ (N : ℝ) := fun N _ ↦ Nat.cast_nonneg N
  have hσ : ∀ N ∈ (Set.univ : Set ℕ), 0 ≤ σ N := fun N hN ↦ mul_nonneg (norm_nonneg _) (hσ₀ N hN)
  have hκ_inf : sInf (κ '' Set.univ) = 0 := by
    refine le_antisymm ?_ (le_csInf ⟨κ 0, 0, mem_univ _, rfl⟩ ?_)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have htend : Tendsto (fun N : ℕ ↦ (2 : ℝ) * (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul 2
      obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
      have hbdd : BddBelow (κ '' Set.univ) := ⟨0, by rintro _ ⟨n, hn, rfl⟩; exact hκ n hn⟩
      exact (csInf_le hbdd ⟨N, mem_univ N, rfl⟩).trans hN.le
    · rintro _ ⟨N, _, rfl⟩; exact hκ N (mem_univ N)
  refine ⟨not_finiteDimensional_lp2, invSuccDiagLp2_ne_zero_and_injective.1,
    invSuccDiagLp2_ne_zero_and_injective.2, geomDecaySeqLp2_ne_zero,
    isConcaveIndexFunction_variationalSourceFn Set.univ_nonempty hκ hσ hκ_inf, ?_⟩
  exact isVariationalSourceCond_of_proj_norm invSuccDiagLp2 Set.univ geomDecaySeqLp2
    Set.univ Set.univ_nonempty cutoffProjLp2 (fun N _ ↦ isSymmetric_cutoffProjLp2 N)
    (fun N _ ↦ cutoffProjLp2_idem N) κ (fun N ↦ (N : ℝ)) hκ hσ₀
    (fun N _ ↦ norm_sub_cutoffProjLp2_geomDecaySeqLp2_le N)
    (fun N _ f _ _ ↦ norm_cutoffProjLp2_sub_le_invSuccDiagLp2 N f)

/-! #### Finite-dimensional witness on `EuclideanSpace ℝ (Fin 2)` -/

/-- First-coordinate orthogonal projection `!₂[x 0, x 1] ↦ !₂[x 0, 0]` on
`EuclideanSpace ℝ (Fin 2)`. -/
def fstCoordProjFinTwo : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ !₂[x 0, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
    1 fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [sq_nonneg (x 1)]

/-- Coordinate evaluation of `fstCoordProjFinTwo`. -/
@[simp, grind =]
theorem fstCoordProjFinTwo_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    fstCoordProjFinTwo x i = if i = 0 then x 0 else 0 := by
  change (!₂[x 0, 0] : EuclideanSpace ℝ (Fin 2)) i = if i = 0 then x 0 else 0
  fin_cases i <;> simp

/-- **Finite-dimensional witness on `EuclideanSpace ℝ (Fin 2)`.** -/
theorem finTwo_variationalSource_witness :
    let f₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let yδ : EuclideanSpace ℝ (Fin 2) := !₂[3 / 2, 0]
    let ψ : ℝ → ℝ := variationalSourceFn ({0} : Set ℕ) 0 (fun _ ↦ 0) (fun _ ↦ ‖f₀‖ * 1)
    fstCoordProjFinTwo ≠ 0 ∧ ¬ Function.Injective fstCoordProjFinTwo ∧
      (∀ δ : ℝ, ψ δ = 2 * Real.sqrt δ) ∧
      IsConcaveIndexFunction ψ ∧
      IsVariationalSourceCond fstCoordProjFinTwo Set.univ f₀ ψ ∧
      (∃ α > 0, ∀ fα : EuclideanSpace ℝ (Fin 2),
        IsMinOn (fun f ↦ ‖fstCoordProjFinTwo f - yδ‖ ^ 2 + α * ‖f‖ ^ 2) Set.univ fα →
          ‖fα - f₀‖ ≤ 2) := by
  intro f₀ yδ ψ
  have hf₀_norm : ‖f₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [f₀]
  have hψ_eq : ∀ δ : ℝ, ψ δ = 2 * Real.sqrt δ := fun δ ↦ by
    dsimp [ψ]; rw [variationalSourceFn_singleton, hf₀_norm]; ring
  have hne0 : fstCoordProjFinTwo ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      T !₂[1, 0] 0) h0
    simp at h
  have hninj : ¬ Function.Injective fstCoordProjFinTwo := fun hinj ↦ by
    have heq : fstCoordProjFinTwo !₂[0, 1] = fstCoordProjFinTwo !₂[0, 0] := by
      ext i; fin_cases i <;> simp
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (hinj heq)
    norm_num at this
  have hsymm : ∀ x y, ⟪fstCoordProjFinTwo x, y⟫_ℝ = ⟪x, fstCoordProjFinTwo y⟫_ℝ := fun x y ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, fstCoordProjFinTwo_apply, RCLike.inner_apply,
      conj_trivial]
    norm_num
  have hidem : ∀ x, fstCoordProjFinTwo (fstCoordProjFinTwo x) = fstCoordProjFinTwo x := fun x ↦ by
    ext i; fin_cases i <;> simp
  have hvsc : IsVariationalSourceCond fstCoordProjFinTwo Set.univ f₀ ψ :=
    isVariationalSourceCond_of_proj_norm fstCoordProjFinTwo Set.univ f₀ ({0} : Set ℕ)
      (singleton_nonempty 0) (fun _ ↦ fstCoordProjFinTwo) (fun _ _ ↦ hsymm)
      (fun _ _ ↦ hidem) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ by
        have hfix : fstCoordProjFinTwo f₀ = f₀ := by ext i; fin_cases i <;> norm_num [f₀]
        rw [hfix, sub_self, norm_zero])
      (fun _ _ f _ _ ↦ by rw [map_sub, one_mul])
  have hconc_idx : IsConcaveIndexFunction ψ := by
    rw [show ψ = fun δ ↦ 2 * Real.sqrt δ from funext hψ_eq]
    exact isConcaveIndexFunction_sqrt_mul zero_le_two
  have hnoise : ‖fstCoordProjFinTwo f₀ - yδ‖ ≤ (1 / 2 : ℝ) := by
    have hsq : ‖fstCoordProjFinTwo f₀ - yδ‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [f₀, yδ]; norm_num
    nlinarith [norm_nonneg (fstCoordProjFinTwo f₀ - yδ)]
  have hderiv : HasDerivAt ψ 1 (4 * (1 / 2 : ℝ) ^ 2) := by
    rw [show ψ = fun δ ↦ 2 * Real.sqrt δ from funext hψ_eq,
      show 4 * (1 / 2 : ℝ) ^ 2 = (1 : ℝ) by norm_num]
    simpa using (Real.hasDerivAt_sqrt one_ne_zero).const_mul 2
  obtain ⟨α, hα, hrate⟩ := exists_alpha_norm_sub_le_of_hasDerivAt fstCoordProjFinTwo Set.univ
    (mem_univ f₀) (by norm_num) hnoise hvsc hconc_idx.concaveOn hderiv one_pos
  refine ⟨hne0, hninj, hψ_eq, hconc_idx, hvsc, α, hα, fun fα hmin ↦ ?_⟩
  have h1 := hrate fα (mem_univ fα) hmin
  have hval : Real.sqrt (2 * ψ (4 * (1 / 2 : ℝ) ^ 2)) = 2 := by
    rw [hψ_eq, show 4 * (1 / 2 : ℝ) ^ 2 = (1 : ℝ) by norm_num, Real.sqrt_one,
      show (2 : ℝ) * (2 * 1) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  exact h1.trans_eq hval

/-- **Negative witness in the kernel:** `f₀' = !₂[0, 1] ∈ ker fstCoordProjFinTwo` fails
`IsVariationalSourceCond` for every index function `ψ`. -/
theorem not_isVariationalSourceCond_ker_finTwo (ψ : ℝ → ℝ) (hψ : IsIndexFunction ψ) :
    ¬ IsVariationalSourceCond fstCoordProjFinTwo Set.univ !₂[0, 1] ψ := by
  intro hvsc
  have h := hvsc.apply (mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
  have hT : fstCoordProjFinTwo (0 : EuclideanSpace ℝ (Fin 2)) -
      fstCoordProjFinTwo (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i; fin_cases i <;> simp
  rw [hT, norm_zero, zero_pow two_ne_zero, hψ.zero, add_zero, sub_zero,
    zero_sub, norm_neg, real_inner_self_eq_norm_sq] at h
  have hnorm : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  rw [hnorm] at h
  linarith

/-! #### Sharpness witness when `sInf (κ '' S) > 0` -/

/-- **Sharpness witness for `sInf (κ '' S) = 0`:** when `S = {0}`, `κ 0 = 1`, `P 0 = 0`, and
`f₀ = !₂[1, 0]`, conditions `(C₁)`, `(C₂)`, and `IsVariationalSourceCond` hold, yet `ψ 0 = 2 > 0`
so `ψ` fails `IsIndexFunction`. -/
theorem variationalSourceFn_sharpness_witness :
    let S : Set ℕ := {0}
    let κ : ℕ → ℝ := fun _ ↦ 1
    let σ : ℕ → ℝ := fun _ ↦ 1
    let f₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let P : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun _ ↦ 0
    let ψ : ℝ → ℝ := variationalSourceFn S 0 κ σ
    0 < sInf (κ '' S) ∧
      (∀ r ∈ S, ‖f₀ - P r f₀‖ ≤ κ r) ∧
      (∀ r ∈ S, ∀ f : EuclideanSpace ℝ (Fin 2), ‖f - f₀‖ ≤ 4 * ‖f₀‖ →
        ⟪f₀, P r (f₀ - f)⟫_ℝ ≤ σ r * ‖fstCoordProjFinTwo f₀ - fstCoordProjFinTwo f‖ +
          0 * κ r * ‖f₀ - f‖) ∧
      IsVariationalSourceCond fstCoordProjFinTwo Set.univ f₀ ψ ∧
      0 < ψ 0 ∧ ¬ IsIndexFunction ψ := by
  intro S κ σ f₀ P ψ
  have hsInf : sInf (κ '' S) = 1 := by simp [S, κ]
  have hC1 : ∀ r ∈ S, ‖f₀ - P r f₀‖ ≤ κ r := fun r _ ↦ by
    rw [show P r f₀ = 0 from rfl, sub_zero, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [f₀, κ]
  have hC2 : ∀ r ∈ S, ∀ f : EuclideanSpace ℝ (Fin 2), ‖f - f₀‖ ≤ 4 * ‖f₀‖ →
      ⟪f₀, P r (f₀ - f)⟫_ℝ ≤ σ r * ‖fstCoordProjFinTwo f₀ - fstCoordProjFinTwo f‖ +
        0 * κ r * ‖f₀ - f‖ := fun r _ f _ ↦ by
    rw [show P r (f₀ - f) = 0 from rfl, inner_zero_right, zero_mul, zero_mul, add_zero]
    exact mul_nonneg zero_le_one (norm_nonneg _)
  have hvsc : IsVariationalSourceCond fstCoordProjFinTwo Set.univ f₀ ψ :=
    isVariationalSourceCond_of_proj fstCoordProjFinTwo Set.univ f₀ S (singleton_nonempty 0)
      P (fun _ _ x y ↦ by simp [P]) 0 le_rfl κ σ (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ zero_le_one) hC1 (fun r hr f _ hball ↦ hC2 r hr f hball)
  have hzero : ψ 0 = 2 := by
    dsimp [ψ]; rw [variationalSourceFn_singleton]; norm_num [κ, σ]
  exact ⟨by linarith, hC1, hC2, hvsc, by linarith, fun hidx ↦ by linarith [hidx.zero]⟩

end Witnesses

end InnerProductSpace
