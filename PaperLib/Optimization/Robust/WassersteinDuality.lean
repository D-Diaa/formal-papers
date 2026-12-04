module

public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm

import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
import Mathlib.Data.EReal.BigOperators

/-!
# Empirical Wasserstein Distributionally Robust Optimization Duality

Foundational duality theory for distributionally robust optimization over empirical
`m`-Wasserstein ambiguity balls:

1. **Primal, inner-dual, and dual-objective definitions**:
   `PaperLib.Optimization.empiricalWassersteinPrimalVal`,
   `PaperLib.Optimization.empiricalWassersteinInnerDual`, and
   `PaperLib.Optimization.empiricalWassersteinDualObj`, with definitional, monotonicity,
   evaluation, and non-bottom (`≠ ⊥`) / infinity (`= ⊤`) APIs.
2. **Weak duality without measurability of the loss**:
   `PaperLib.Optimization.integral_le_empiricalWassersteinDualObj` and
   `PaperLib.Optimization.empiricalWassersteinPrimalVal_le_iInf_dual` for arbitrary real-valued
   objectives `h : Ξ → ℝ` (assuming only `Integrable h P` on the primal side, with no global
   measurability on `h` or the support `S`).
3. **Strong duality for positive radii**:
   `PaperLib.Optimization.empiricalWassersteinPrimalVal_eq_iInf_dual` for `0 < ρ`, `0 < m`,
   `0 < N`, and sample points in `S`, proved via two-dimensional Hahn--Banach open-convex
   separation (`geometric_hahn_banach_open`) and discrete coupling representation
   (`MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling`).
4. **Complementary slackness discrete primal recovery**:
   `PaperLib.Optimization.empiricalWasserstein_primal_recovery` showing that pointwise inner-dual
   maximizers satisfying complementary slackness induce an empirical probability measure attaining
   both the primal supremum and the dual infimum.
5. **Non-vacuity and zero-radius sharpness witnesses on `ℝ`**:
   private witnesses showing non-trivial primal attainment and a strict duality gap
   `(1 : EReal) < ⊤` when `ρ = 0` and `h = Real.exp`.

## Main declarations

- `PaperLib.Optimization.empiricalWassersteinPrimalVal`,
  `PaperLib.Optimization.empiricalWassersteinInnerDual`,
  `PaperLib.Optimization.empiricalWassersteinDualObj`.
- `PaperLib.Optimization.le_empiricalWassersteinPrimalVal`,
  `PaperLib.Optimization.le_empiricalWassersteinInnerDual`,
  `PaperLib.Optimization.empiricalWassersteinInnerDual_mono`,
  `PaperLib.Optimization.empiricalWassersteinDualObj_ne_bot`.
- `PaperLib.Optimization.integral_le_empiricalWassersteinDualObj`,
  `PaperLib.Optimization.empiricalWassersteinPrimalVal_le_iInf_dual`.
- `PaperLib.Optimization.empiricalWassersteinPrimalVal_eq_iInf_dual`.
- `PaperLib.Optimization.empiricalWasserstein_primal_recovery`.
-/

public section

namespace PaperLib.Optimization

open ChanceConstrained MeasureTheory
open scoped ENNReal

/-! ### 1. Primal, Inner Dual, and Dual Objective Definitions -/

section PrimalDualDefs

section DualDefs

variable {Ξ : Type*} [PseudoMetricSpace Ξ]

/-- The inner robustification supremum `⨆ y ∈ S, (h y - η * dist y z ^ m : EReal)` at dual
multiplier `η` and center `z`. Returns `⊥` when `S = ∅`. -/
@[expose] noncomputable def empiricalWassersteinInnerDual (m : ℝ) (S : Set Ξ) (h : Ξ → ℝ) (η : ℝ)
    (z : Ξ) : EReal :=
  ⨆ y ∈ S, ((h y - η * dist y z ^ m : ℝ) : EReal)

/-- Definitional formula for `PaperLib.Optimization.empiricalWassersteinInnerDual`. -/
theorem empiricalWassersteinInnerDual_def (m : ℝ) (S : Set Ξ) (h : Ξ → ℝ) (η : ℝ) (z : Ξ) :
    empiricalWassersteinInnerDual m S h η z =
      ⨆ y ∈ S, ((h y - η * dist y z ^ m : ℝ) : EReal) :=
  rfl

/-- Over an empty support set, `PaperLib.Optimization.empiricalWassersteinInnerDual` equals `⊥`. -/
@[simp, grind =]
theorem empiricalWassersteinInnerDual_empty (m : ℝ) (h : Ξ → ℝ) (η : ℝ) (z : Ξ) :
    empiricalWassersteinInnerDual m ∅ h η z = ⊥ := by
  simp [empiricalWassersteinInnerDual_def]

/-- Over a singleton support set `{y}`, `PaperLib.Optimization.empiricalWassersteinInnerDual`
reduces to `(h y : EReal) - (η : EReal) * ((dist y z ^ m : ℝ) : EReal)`. -/
@[simp, grind =]
theorem empiricalWassersteinInnerDual_singleton (m : ℝ) (y : Ξ) (h : Ξ → ℝ) (η : ℝ)
    (z : Ξ) :
    empiricalWassersteinInnerDual m {y} h η z =
      (h y : EReal) - (η : EReal) * ((dist y z ^ m : ℝ) : EReal) := by
  simp [empiricalWassersteinInnerDual_def]

/-- Any point `y ∈ S` bounds `PaperLib.Optimization.empiricalWassersteinInnerDual m S h η z` from
below. -/
theorem le_empiricalWassersteinInnerDual {m : ℝ} {S : Set Ξ} {h : Ξ → ℝ} {η : ℝ} {z y : Ξ}
    (hy : y ∈ S) :
    ((h y - η * dist y z ^ m : ℝ) : EReal) ≤ empiricalWassersteinInnerDual m S h η z :=
  le_iSup₂ (f := fun y _ ↦ ((h y - η * dist y z ^ m : ℝ) : EReal)) y hy

/-- Upper bound characterization for `PaperLib.Optimization.empiricalWassersteinInnerDual`. -/
theorem empiricalWassersteinInnerDual_le_iff {m : ℝ} {S : Set Ξ} {h : Ξ → ℝ} {η : ℝ} {z : Ξ}
    {a : EReal} :
    empiricalWassersteinInnerDual m S h η z ≤ a ↔
      ∀ y ∈ S, ((h y - η * dist y z ^ m : ℝ) : EReal) ≤ a :=
  iSup₂_le_iff

/-- Monotonicity of `PaperLib.Optimization.empiricalWassersteinInnerDual` in `h` on `S`. -/
theorem empiricalWassersteinInnerDual_mono {m : ℝ} {S : Set Ξ} {h₁ h₂ : Ξ → ℝ} (η : ℝ) (z : Ξ)
    (hh : ∀ y ∈ S, h₁ y ≤ h₂ y) :
    empiricalWassersteinInnerDual m S h₁ η z ≤ empiricalWassersteinInnerDual m S h₂ η z := by
  refine empiricalWassersteinInnerDual_le_iff.mpr fun y hy ↦ ?_
  exact (EReal.coe_le_coe_iff.mpr (sub_le_sub_right (hh y hy) _)).trans
    (le_empiricalWassersteinInnerDual hy)

/-- Monotonicity of `PaperLib.Optimization.empiricalWassersteinInnerDual` in the support `S`. -/
theorem empiricalWassersteinInnerDual_mono_support {m : ℝ} {S₁ S₂ : Set Ξ} (h : Ξ → ℝ) (η : ℝ)
    (z : Ξ) (hS : S₁ ⊆ S₂) :
    empiricalWassersteinInnerDual m S₁ h η z ≤ empiricalWassersteinInnerDual m S₂ h η z :=
  empiricalWassersteinInnerDual_le_iff.mpr fun _ hy ↦ le_empiricalWassersteinInnerDual (hS hy)

/-- Antitonicity of `PaperLib.Optimization.empiricalWassersteinInnerDual` in `η`. -/
theorem empiricalWassersteinInnerDual_antitone_eta {m : ℝ} {S : Set Ξ} {h : Ξ → ℝ}
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (z : Ξ) :
    empiricalWassersteinInnerDual m S h η₂ z ≤ empiricalWassersteinInnerDual m S h η₁ z := by
  refine empiricalWassersteinInnerDual_le_iff.mpr fun y hy ↦ ?_
  have hle : h y - η₂ * dist y z ^ m ≤ h y - η₁ * dist y z ^ m :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hη (Real.rpow_nonneg dist_nonneg m)) (h y)
  exact (EReal.coe_le_coe_iff.mpr hle).trans (le_empiricalWassersteinInnerDual hy)

/-- When `S` is nonempty, `PaperLib.Optimization.empiricalWassersteinInnerDual` is never `⊥`. -/
theorem empiricalWassersteinInnerDual_ne_bot {m : ℝ} {S : Set Ξ} (hS : S.Nonempty) (h : Ξ → ℝ)
    (η : ℝ) (z : Ξ) :
    empiricalWassersteinInnerDual m S h η z ≠ ⊥ := by
  obtain ⟨y, hy⟩ := hS
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_empiricalWassersteinInnerDual hy)

/-- When `z ∈ S` and `0 < m`, `PaperLib.Optimization.empiricalWassersteinInnerDual m S h η z` is
at least `(h z : EReal)`. -/
theorem le_empiricalWassersteinInnerDual_self {m : ℝ} (hm : 0 < m) {S : Set Ξ} (h : Ξ → ℝ)
    (η : ℝ) {z : Ξ} (hz : z ∈ S) :
    (h z : EReal) ≤ empiricalWassersteinInnerDual m S h η z := by
  have hle := le_empiricalWassersteinInnerDual (m := m) (η := η) (z := z) (h := h) hz
  simpa [dist_self, Real.zero_rpow hm.ne'] using hle

/-- The empirical `m`-Wasserstein Lagrangian dual objective at multiplier `η : ℝ`, defined as
`((η * ρ ^ m : ℝ) : EReal) + (((N : ℝ)⁻¹ : ℝ) : EReal) * ∑ i, innerDual m S h η (ξ i)`. -/
@[expose] noncomputable def empiricalWassersteinDualObj (m : ℝ) (S : Set Ξ) {N : ℕ} (ξ : Fin N → Ξ)
    (ρ : ℝ) (h : Ξ → ℝ) (η : ℝ) : EReal :=
  ((η * ρ ^ m : ℝ) : EReal) +
    (((N : ℝ)⁻¹ : ℝ) : EReal) * ∑ i : Fin N, empiricalWassersteinInnerDual m S h η (ξ i)

/-- Definitional formula for `PaperLib.Optimization.empiricalWassersteinDualObj`. -/
theorem empiricalWassersteinDualObj_def (m : ℝ) (S : Set Ξ) {N : ℕ} (ξ : Fin N → Ξ) (ρ : ℝ)
    (h : Ξ → ℝ) (η : ℝ) :
    empiricalWassersteinDualObj m S ξ ρ h η =
      ((η * ρ ^ m : ℝ) : EReal) +
        (((N : ℝ)⁻¹ : ℝ) : EReal) * ∑ i : Fin N, empiricalWassersteinInnerDual m S h η (ξ i) :=
  rfl

/-- With `N = 0` samples, `PaperLib.Optimization.empiricalWassersteinDualObj` reduces to
`(η : EReal) * (ρ ^ m : EReal)`. -/
@[simp, grind =]
theorem empiricalWassersteinDualObj_zero_samples (m : ℝ) (S : Set Ξ) (ξ : Fin 0 → Ξ) (ρ : ℝ)
    (h : Ξ → ℝ) (η : ℝ) :
    empiricalWassersteinDualObj m S ξ ρ h η = (η : EReal) * ((ρ ^ m : ℝ) : EReal) := by
  simp [empiricalWassersteinDualObj_def]

private lemma finset_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact EReal.add_ne_bot_iff.mpr ⟨hf i (Finset.mem_insert_self i t),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)⟩

/-- Whenever `S` is nonempty, `PaperLib.Optimization.empiricalWassersteinDualObj` is never `⊥`. -/
theorem empiricalWassersteinDualObj_ne_bot {m : ℝ} {S : Set Ξ} (hS : S.Nonempty) {N : ℕ}
    (ξ : Fin N → Ξ) (ρ : ℝ) (h : Ξ → ℝ) (η : ℝ) :
    empiricalWassersteinDualObj m S ξ ρ h η ≠ ⊥ := by
  rw [empiricalWassersteinDualObj_def]
  refine EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, ?_⟩
  have hsum : ∑ i : Fin N, empiricalWassersteinInnerDual m S h η (ξ i) ≠ ⊥ :=
    finset_sum_ne_bot Finset.univ fun i _ ↦ empiricalWassersteinInnerDual_ne_bot hS h η (ξ i)
  have hc0 : (0 : EReal) ≤ (((N : ℝ)⁻¹ : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg N))
  exact (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inr hsum,
    Or.inl (EReal.coe_ne_top _), Or.inl hc0⟩

/-- If `S` is nonempty, `0 < N`, and at least one inner dual term is `⊤`, then
`PaperLib.Optimization.empiricalWassersteinDualObj` equals `⊤`. -/
theorem empiricalWassersteinDualObj_eq_top_of_innerDual_eq_top {m : ℝ} {S : Set Ξ}
    (hS : S.Nonempty) {N : ℕ} (hN : 0 < N) (ξ : Fin N → Ξ) (ρ : ℝ) (h : Ξ → ℝ) (η : ℝ)
    {i₀ : Fin N} (hi₀ : empiricalWassersteinInnerDual m S h η (ξ i₀) = ⊤) :
    empiricalWassersteinDualObj m S ξ ρ h η = ⊤ := by
  classical
  have hsum_top : ∑ i : Fin N, empiricalWassersteinInnerDual m S h η (ξ i) = ⊤ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀]
    exact EReal.top_add_of_ne_bot (finset_sum_ne_bot _ fun i _ ↦
      empiricalWassersteinInnerDual_ne_bot hS h η (ξ i))
  have hpos : (0 : EReal) < (((N : ℝ)⁻¹ : ℝ) : EReal) :=
    EReal.coe_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hN))
  rw [empiricalWassersteinDualObj_def, hsum_top, EReal.mul_top_of_pos hpos]
  exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)

/-- Monotonicity of `PaperLib.Optimization.empiricalWassersteinDualObj` in `h` on `S`. -/
theorem empiricalWassersteinDualObj_mono {m : ℝ} {S : Set Ξ} {N : ℕ} (ξ : Fin N → Ξ) (ρ : ℝ)
    {h₁ h₂ : Ξ → ℝ} (η : ℝ) (hh : ∀ y ∈ S, h₁ y ≤ h₂ y) :
    empiricalWassersteinDualObj m S ξ ρ h₁ η ≤ empiricalWassersteinDualObj m S ξ ρ h₂ η := by
  rw [empiricalWassersteinDualObj_def, empiricalWassersteinDualObj_def]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.mpr (by positivity)))
  exact Finset.sum_le_sum fun i _ ↦ empiricalWassersteinInnerDual_mono η (ξ i) hh

end DualDefs

section PrimalDefs

variable {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]

/-- The worst-case expectation `⨆ P ∈ empiricalWassersteinBall r S ξ ρ, ∫ x, h x ∂P` over
`P`-integrable distributions in the empirical `r`-Wasserstein ball. Returns `⊥` when no
integrable feasible distribution exists. -/
@[expose] noncomputable def empiricalWassersteinPrimalVal (r : ℝ≥0∞) (S : Set Ξ) {N : ℕ}
    (ξ : Fin N → Ξ) (ρ : ℝ) (h : Ξ → ℝ) : EReal :=
  ⨆ (P ∈ ChanceConstrained.empiricalWassersteinBall r S ξ ρ) (_ : Integrable h P),
    ((∫ x, h x ∂P : ℝ) : EReal)

/-- Definitional formula for `PaperLib.Optimization.empiricalWassersteinPrimalVal`. -/
theorem empiricalWassersteinPrimalVal_def (r : ℝ≥0∞) (S : Set Ξ) {N : ℕ} (ξ : Fin N → Ξ)
    (ρ : ℝ) (h : Ξ → ℝ) :
    empiricalWassersteinPrimalVal r S ξ ρ h =
      ⨆ (P ∈ ChanceConstrained.empiricalWassersteinBall r S ξ ρ) (_ : Integrable h P),
        ((∫ x, h x ∂P : ℝ) : EReal) :=
  rfl

/-- Over an empty support set `∅`, `PaperLib.Optimization.empiricalWassersteinPrimalVal` equals
`⊥`. -/
@[simp, grind =]
theorem empiricalWassersteinPrimalVal_empty_support (r : ℝ≥0∞) {N : ℕ} (ξ : Fin N → Ξ)
    (ρ : ℝ) (h : Ξ → ℝ) :
    empiricalWassersteinPrimalVal r ∅ ξ ρ h = ⊥ := by
  rw [empiricalWassersteinPrimalVal_def]
  refine le_antisymm (iSup₂_le fun P hP ↦ ?_) bot_le
  have hprob : IsProbabilityMeasure P := (mem_empiricalWassersteinBall_iff.mp hP).1
  have hnull : P (∅ : Set Ξ)ᶜ = 0 := (mem_empiricalWassersteinBall_iff.mp hP).2.1
  rw [Set.compl_empty, hprob.measure_univ] at hnull
  exact absurd hnull one_ne_zero

/-- Any distribution `P` in the empirical Wasserstein ball that integrates `h` bounds
`PaperLib.Optimization.empiricalWassersteinPrimalVal` from below. -/
theorem le_empiricalWassersteinPrimalVal {r : ℝ≥0∞} {S : Set Ξ} {N : ℕ} {ξ : Fin N → Ξ}
    {ρ : ℝ} {h : Ξ → ℝ} {P : Measure Ξ}
    (hP : P ∈ ChanceConstrained.empiricalWassersteinBall r S ξ ρ) (hint : Integrable h P) :
    ((∫ x, h x ∂P : ℝ) : EReal) ≤ empiricalWassersteinPrimalVal r S ξ ρ h :=
  le_iSup₂ (f := fun P _ ↦ ⨆ (_ : Integrable h P), ((∫ x, h x ∂P : ℝ) : EReal)) P hP
    |>.trans' (le_iSup (fun _ : Integrable h P ↦ ((∫ x, h x ∂P : ℝ) : EReal)) hint)

/-- Upper bound characterization for `PaperLib.Optimization.empiricalWassersteinPrimalVal`. -/
theorem empiricalWassersteinPrimalVal_le {r : ℝ≥0∞} {S : Set Ξ} {N : ℕ} {ξ : Fin N → Ξ}
    {ρ : ℝ} {h : Ξ → ℝ} {a : EReal}
    (ha : ∀ P ∈ ChanceConstrained.empiricalWassersteinBall r S ξ ρ, Integrable h P →
      ((∫ x, h x ∂P : ℝ) : EReal) ≤ a) :
    empiricalWassersteinPrimalVal r S ξ ρ h ≤ a :=
  iSup₂_le fun P hP ↦ iSup_le fun hint ↦ ha P hP hint

/-- Monotonicity of `PaperLib.Optimization.empiricalWassersteinPrimalVal` in the radius `ρ`. -/
theorem empiricalWassersteinPrimalVal_mono_radius (r : ℝ≥0∞) (S : Set Ξ) {N : ℕ}
    (ξ : Fin N → Ξ) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (h : Ξ → ℝ) :
    empiricalWassersteinPrimalVal r S ξ ρ₁ h ≤ empiricalWassersteinPrimalVal r S ξ ρ₂ h :=
  empiricalWassersteinPrimalVal_le fun _ hP hint ↦
    le_empiricalWassersteinPrimalVal (empiricalWassersteinBall_mono_radius r S ξ hρ hP) hint

/-- Monotonicity of `PaperLib.Optimization.empiricalWassersteinPrimalVal` in the support `S`. -/
theorem empiricalWassersteinPrimalVal_mono_support (r : ℝ≥0∞) {S₁ S₂ : Set Ξ} {N : ℕ}
    (ξ : Fin N → Ξ) (ρ : ℝ) (hS : S₁ ⊆ S₂) (h : Ξ → ℝ) :
    empiricalWassersteinPrimalVal r S₁ ξ ρ h ≤ empiricalWassersteinPrimalVal r S₂ ξ ρ h :=
  empiricalWassersteinPrimalVal_le fun _ hP hint ↦
    le_empiricalWassersteinPrimalVal (empiricalWassersteinBall_mono_support r ξ ρ hS hP) hint

end PrimalDefs

end PrimalDualDefs

/-! ### 2. Weak Duality Without Measurability of `h` -/

private lemma nonempty_of_mem_empiricalWassersteinBall {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] {r : ℝ≥0∞} {S : Set Ξ} {N : ℕ} {ξ : Fin N → Ξ} {ρ : ℝ} {P : Measure Ξ}
    (hP : P ∈ ChanceConstrained.empiricalWassersteinBall r S ξ ρ) :
    S.Nonempty := by
  by_contra hS
  rw [Set.not_nonempty_iff_eq_empty] at hS
  have hprob : IsProbabilityMeasure P := (mem_empiricalWassersteinBall_iff.mp hP).1
  have hnull : P Sᶜ = 0 := (mem_empiricalWassersteinBall_iff.mp hP).2.1
  rw [hS, Set.compl_empty, hprob.measure_univ] at hnull
  exact one_ne_zero hnull

private lemma ae_mem_image_empiricalFiniteMeasure {Ξ : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] [DecidableEq Ξ] {N : ℕ} (ξ : Fin N → Ξ) :
    ∀ᵐ u ∂(TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ),
      u ∈ (Finset.univ.image ξ : Set Ξ) := by
  refine ae_iff.mpr ?_
  rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp

section WeakDuality

variable {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
  [SecondCountableTopology Ξ] [MeasurableSingletonClass Ξ]

/-- **Pointwise weak Wasserstein duality without measurability of `h`**: for `0 < m`, `0 ≤ ρ`,
`0 < N`, any feasible `P` integrating `h`, and any `η ≥ 0`, the expected loss under `P` is at most
`empiricalWassersteinDualObj m S ξ ρ h η`. -/
theorem integral_le_empiricalWassersteinDualObj {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    {N : ℕ} (hN : 0 < N) {S : Set Ξ} {ξ : Fin N → Ξ} {h : Ξ → ℝ} {P : Measure Ξ} {η : ℝ}
    (hP : P ∈ ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal m) S ξ ρ)
    (hint : Integrable h P) (hη : 0 ≤ η) :
    ((∫ x, h x ∂P : ℝ) : EReal) ≤ empiricalWassersteinDualObj m S ξ ρ h η := by
  classical
  have hS_ne : S.Nonempty := nonempty_of_mem_empiricalWassersteinBall hP
  by_cases htop : ∃ i : Fin N, empiricalWassersteinInnerDual m S h η (ξ i) = ⊤
  · obtain ⟨i₀, hi₀⟩ := htop
    rw [empiricalWassersteinDualObj_eq_top_of_innerDual_eq_top hS_ne hN ξ ρ h η hi₀]
    exact le_top
  push Not at htop
  let μ₀ : Measure Ξ := (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ)
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have : IsProbabilityMeasure P := (mem_empiricalWassersteinBall_iff.mp hP).1
  have hW : TauCeti.wassersteinEDist (ENNReal.ofReal m) P μ₀ ≤ ENNReal.ofReal ρ :=
    (mem_empiricalWassersteinBall_iff.mp hP).2.2
  have hP_supp : P Sᶜ = 0 := (mem_empiricalWassersteinBall_iff.mp hP).2.1
  let F : Finset Ξ := Finset.univ.image ξ
  let g : Ξ → ℝ := fun a ↦ (empiricalWassersteinInnerDual m S h η a).toReal
  have hg_coe : ∀ i : Fin N, ((g (ξ i) : ℝ) : EReal) =
      empiricalWassersteinInnerDual m S h η (ξ i) := fun i ↦
    EReal.coe_toReal (htop i) (empiricalWassersteinInnerDual_ne_bot hS_ne h η (ξ i))
  have hg_bound : ∀ a ∈ F, ∀ y ∈ S, h y ≤ g a + η * dist y a ^ m := by
    intro a ha y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    have hle : ((h y - η * dist y (ξ i) ^ m : ℝ) : EReal) ≤ ((g (ξ i) : ℝ) : EReal) :=
      (le_empiricalWassersteinInnerDual hy).trans_eq (hg_coe i).symm
    linarith [EReal.coe_le_coe_iff.mp hle]
  let gF : Ξ → ℝ := fun u ↦ ∑ a ∈ F, ({a} : Set Ξ).indicator (fun _ ↦ g a) u
  have hgF_meas : Measurable gF :=
    Finset.measurable_sum F fun a _ ↦ measurable_const.indicator (measurableSet_singleton a)
  have hgF_eq : ∀ a ∈ F, gF a = g a := fun a ha ↦ by
    dsimp [gF]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [Set.indicator_of_notMem, Ne.symm hba]
    · intro haF
      exact absurd ha haF
  have hgF_bdd : ∀ u : Ξ, |gF u| ≤ ∑ a ∈ F, |g a| := fun u ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    by_cases hu : u = a
    · subst hu; simp
    · simp [Set.indicator_of_notMem, hu]
  have hgF_int_μ₀ : Integrable gF μ₀ :=
    Integrable.of_bound hgF_meas.aestronglyMeasurable (∑ a ∈ F, |g a|)
      (.of_forall fun u ↦ by simpa [Real.norm_eq_abs] using hgF_bdd u)
  have hμ₀_ae : ∀ᵐ u ∂μ₀, u ∈ (F : Set Ξ) := ae_mem_image_empiricalFiniteMeasure ξ
  have hp0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hp_top : ENNReal.ofReal m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_real : (ENNReal.ofReal m).toReal = m := ENNReal.toReal_ofReal hm.le
  have hd_meas : Measurable fun z : Ξ × Ξ ↦ dist z.1 z.2 := by
    simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using
      (measurable_edist : Measurable fun z : Ξ × Ξ ↦ edist z.1 z.2).ennreal_toReal
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      ∫ x, h x ∂P ≤ η * (ρ + ε) ^ m + (N : ℝ)⁻¹ * ∑ i : Fin N, g (ξ i) := by
    intro ε hε
    have hlt : TauCeti.wassersteinEDist (ENNReal.ofReal m) P μ₀ < ENNReal.ofReal (ρ + ε) :=
      hW.trans_lt (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hρ hε) |>.mpr
        (lt_add_of_pos_right ρ hε))
    obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hlt
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hlint_le : ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ m) ∂π ≤
        ENNReal.ofReal ((ρ + ε) ^ m) := by
      have hpow : ∫⁻ z, edist z.1 z.2 ^ m ∂π ≤ ENNReal.ofReal ((ρ + ε) ^ m) := by
        rw [← hp_real, ← TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp_top measurable_edist.aemeasurable,
          hp_real, ← ENNReal.ofReal_rpow_of_nonneg (add_nonneg hρ hε.le) hm.le]
        exact ENNReal.rpow_le_rpow hπ_lt.le hm.le
      refine le_trans (le_of_eq (lintegral_congr fun z ↦ ?_)) hpow
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hm.le]
    have hdist_int : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2 ^ m) π := by
      refine ⟨(hd_meas.pow_const m).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hcongr : ∫⁻ z, ‖dist z.1 z.2 ^ m‖ₑ ∂π = ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ m) ∂π :=
        lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg dist_nonneg m)
      rw [hcongr]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    have hdist_real : ∫ z, dist z.1 z.2 ^ m ∂π ≤ (ρ + ε) ^ m := by
      rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (add_nonneg hρ hε.le) m),
        ofReal_integral_eq_lintegral_ofReal hdist_int
          (.of_forall fun z ↦ Real.rpow_nonneg dist_nonneg m)]
      exact hlint_le
    have h1_int : Integrable (fun z : Ξ × Ξ ↦ h z.1) π := by
      refine (integrable_map_measure (f := Prod.fst) (g := h) ?_
        measurable_fst.aemeasurable).mp ?_
      · rw [← Measure.fst, hπ.fst_eq]
        exact hint.aestronglyMeasurable
      · rw [← Measure.fst, hπ.fst_eq]
        exact hint
    have h2_int : Integrable (fun z : Ξ × Ξ ↦ gF z.2) π := by
      refine (integrable_map_measure (f := Prod.snd) (g := gF) ?_
        measurable_snd.aemeasurable).mp ?_
      · exact hgF_meas.aestronglyMeasurable
      · rw [← Measure.snd, hπ.snd_eq]
        exact hgF_int_μ₀
    have hae1 : ∀ᵐ z ∂π, z.1 ∈ S :=
      hπ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_iff.mpr hP_supp)
    have hae2 : ∀ᵐ z ∂π, z.2 ∈ (F : Set Ξ) :=
      hπ.measurePreserving_snd.quasiMeasurePreserving.ae hμ₀_ae
    have hae_le : ∀ᵐ z ∂π, h z.1 ≤ gF z.2 + η * dist z.1 z.2 ^ m := by
      filter_upwards [hae1, hae2] with z hz1 hz2
      rw [hgF_eq z.2 (Finset.mem_coe.mp hz2)]
      exact hg_bound z.2 (Finset.mem_coe.mp hz2) z.1 hz1
    have hint_mono : ∫ z : Ξ × Ξ, h z.1 ∂π ≤
        ∫ z : Ξ × Ξ, gF z.2 ∂π + ∫ z : Ξ × Ξ, η * dist z.1 z.2 ^ m ∂π := by
      have hle := integral_mono_ae h1_int (h2_int.add (hdist_int.const_mul η)) hae_le
      simpa only [Pi.add_apply] using hle.trans_eq (integral_add h2_int (hdist_int.const_mul η))
    have h1_eq : ∫ z, h z.1 ∂π = ∫ x, h x ∂P := by
      have hm_eq := integral_map (μ := π) measurable_fst.aemeasurable
        (by rw [← Measure.fst, hπ.fst_eq]; exact hint.aestronglyMeasurable)
      rw [← Measure.fst, hπ.fst_eq] at hm_eq
      exact hm_eq.symm
    have h2_eq : ∫ z, gF z.2 ∂π = (N : ℝ)⁻¹ * ∑ i : Fin N, g (ξ i) := by
      have hm_eq := integral_map (μ := π) measurable_snd.aemeasurable
        (by rw [← Measure.snd, hπ.snd_eq]; exact hgF_meas.aestronglyMeasurable)
      rw [← Measure.snd, hπ.snd_eq,
        TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass] at hm_eq
      simp only [Fintype.card_fin, smul_eq_mul] at hm_eq
      rw [← hm_eq]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ hgF_eq (ξ i)
        (Finset.mem_image_of_mem ξ (Finset.mem_univ i))
    rw [h1_eq, integral_const_mul, h2_eq] at hint_mono
    linarith [mul_le_mul_of_nonneg_left hdist_real hη]
  have htend : Filter.Tendsto
      (fun ε : ℝ ↦ η * (ρ + ε) ^ m + (N : ℝ)⁻¹ * ∑ i : Fin N, g (ξ i))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (η * (ρ + 0) ^ m + (N : ℝ)⁻¹ * ∑ i : Fin N, g (ξ i))) := by
    have hcont : Continuous fun ε : ℝ ↦ η * (ρ + ε) ^ m + (N : ℝ)⁻¹ * ∑ i : Fin N, g (ξ i) :=
      (continuous_const.mul ((continuous_const.add continuous_id).rpow_const
        (fun _ ↦ Or.inr hm.le))).add continuous_const
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hreal_le : ∫ x, h x ∂P ≤ η * ρ ^ m + (N : ℝ)⁻¹ * ∑ i : Fin N, g (ξ i) := by
    simpa only [add_zero] using ge_of_tendsto htend
      (eventually_nhdsWithin_iff.mpr (.of_forall fun ε hε ↦ hbound_eps ε hε))
  have hdual_eq : empiricalWassersteinDualObj m S ξ ρ h η =
      ((η * ρ ^ m + (N : ℝ)⁻¹ * ∑ i : Fin N, g (ξ i) : ℝ) : EReal) := by
    rw [empiricalWassersteinDualObj_def]
    simp_rw [← hg_coe]
    rw [← EReal.coe_finsetSum, ← EReal.coe_mul, ← EReal.coe_add]
  rw [hdual_eq]
  exact EReal.coe_le_coe_iff.mpr hreal_le

/-- **Weak empirical Wasserstein duality**: the primal worst-case expectation supremum is at most
the dual infimum over `η ≥ 0`. -/
theorem empiricalWassersteinPrimalVal_le_iInf_dual {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    {N : ℕ} (hN : 0 < N) (S : Set Ξ) (ξ : Fin N → Ξ) (h : Ξ → ℝ) :
    empiricalWassersteinPrimalVal (ENNReal.ofReal m) S ξ ρ h ≤
      ⨅ (η : ℝ) (_ : 0 ≤ η), empiricalWassersteinDualObj m S ξ ρ h η :=
  le_iInf₂ fun _ hη ↦ empiricalWassersteinPrimalVal_le fun _ hP hint ↦
    integral_le_empiricalWassersteinDualObj hm hρ hN hP hint hη

end WeakDuality

/-! ### 3. Strong Duality for `0 < ρ` via Hahn--Banach and Discrete Couplings -/

section StrongDuality

private lemma empiricalFiniteMeasure_eq_finiteProbMeasure {Ξ : Type*} [MeasurableSpace Ξ]
    {N : ℕ} (hN : 0 < N) (ξ : Fin N → Ξ) :
    (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) =
      finiteProbMeasure ξ (fun _ ↦ (N : ℝ)⁻¹) := by
  rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, finiteProbMeasure_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_fin, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hN), ENNReal.ofReal_natCast]

section StrongDualityHelpers

variable {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]

private lemma exists_ball_mem_gt_of_mem_convexHull_inter {m ρ r : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    {N : ℕ} (hN : 0 < N) {S : Set Ξ} {ξ : Fin N → Ξ} {h : Ξ → ℝ} {a b : ℝ}
    (ha : a < ρ ^ m) (hb : r < b)
    (hab : (a, b) ∈ convexHull ℝ
      {p : ℝ × ℝ | ∃ y : Fin N → Ξ, (∀ i, y i ∈ S) ∧
        p = ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (y i) (ξ i) ^ m,
          (N : ℝ)⁻¹ * ∑ i : Fin N, h (y i))}) :
    ∃ P ∈ ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal m) S ξ ρ,
      Integrable h P ∧ r < ∫ x, h x ∂P := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at hab
  obtain ⟨ι, _, α, z, hα₀, hα₁, hz, hsum⟩ := hab
  choose y hyS hz_eq using hz
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let x : ι × Fin N → Ξ := fun p ↦ y p.1 p.2
  let w : ι × Fin N → ℝ := fun p ↦ α p.1 * (N : ℝ)⁻¹
  have hw : IsWeightVec w := by
    refine ⟨fun p ↦ mul_nonneg (hα₀ p.1) (by positivity), ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_comm (N : ℝ) (α _), mul_assoc, mul_inv_cancel₀ hN_ne, mul_one, hα₁]
  let P : Measure Ξ := finiteProbMeasure x w
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_finiteProbMeasure x hw
  have hP_supp : P Sᶜ = 0 := by
    rw [finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hyS p.1 p.2)), mul_zero]
  let v : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
  let W : (ι × Fin N) → Fin N → ℝ := fun p j ↦ if p.2 = j then α p.1 * (N : ℝ)⁻¹ else 0
  have hW : IsDiscreteCoupling w v W := by
    refine ⟨fun p j ↦ ?_, fun p ↦ ?_, fun j ↦ ?_⟩
    · dsimp [W]
      split_ifs
      · exact mul_nonneg (hα₀ p.1) (inv_nonneg.mpr hN_pos.le)
      · exact le_rfl
    · simp [W, w]
    · rw [Fintype.sum_prod_type]
      simp [W, v, ← Finset.sum_mul, hα₁]
  have hq0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hq_top : ENNReal.ofReal m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_real : (ENNReal.ofReal m).toReal = m := ENNReal.toReal_ofReal hm.le
  have hW_bound := wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    hq0 hq_top x ξ hW
  rw [hq_real, ← empiricalFiniteMeasure_eq_finiteProbMeasure hN ξ] at hW_bound
  have ha_sum : ∑ p : ι × Fin N, α p.1 * (N : ℝ)⁻¹ * dist (x p) (ξ p.2) ^ m = a := by
    rw [Fintype.sum_prod_type]
    calc ∑ k : ι, ∑ i : Fin N, α k * (N : ℝ)⁻¹ * dist (y k i) (ξ i) ^ m
        = ∑ k : ι, α k * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (y k i) (ξ i) ^ m) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ∑ k : ι, α k * (z k).1 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hz_eq k]
      _ = (∑ k : ι, α k • z k).1 := by simp [Prod.fst_sum, smul_eq_mul]
      _ = a := congrArg Prod.fst hsum
  have hsum_enn :
      (∑ p : ι × Fin N, ∑ j : Fin N, ENNReal.ofReal (W p j) * edist (x p) (ξ j) ^ m) =
        ENNReal.ofReal a := by
    have hrow : ∀ p : ι × Fin N,
        (∑ j : Fin N, ENNReal.ofReal (W p j) * edist (x p) (ξ j) ^ m) =
          ENNReal.ofReal (α p.1 * (N : ℝ)⁻¹ * dist (x p) (ξ p.2) ^ m) := fun p ↦ by
      rw [Finset.sum_eq_single p.2]
      · simp only [W, ↓reduceIte, edist_dist]
        rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg hm.le,
          ← ENNReal.ofReal_mul (mul_nonneg (hα₀ p.1) (inv_nonneg.mpr hN_pos.le))]
      · intro j _ hjp
        simp [W, hjp.symm]
      · intro hp2
        exact absurd (Finset.mem_univ p.2) hp2
    calc (∑ p : ι × Fin N, ∑ j : Fin N, ENNReal.ofReal (W p j) * edist (x p) (ξ j) ^ m)
        = ∑ p : ι × Fin N, ENNReal.ofReal (α p.1 * (N : ℝ)⁻¹ * dist (x p) (ξ p.2) ^ m) :=
          Finset.sum_congr rfl fun p _ ↦ hrow p
      _ = ENNReal.ofReal (∑ p : ι × Fin N, α p.1 * (N : ℝ)⁻¹ * dist (x p) (ξ p.2) ^ m) :=
          (ENNReal.ofReal_sum_of_nonneg fun p _ ↦
            mul_nonneg (mul_nonneg (hα₀ p.1) (inv_nonneg.mpr hN_pos.le))
              (Real.rpow_nonneg dist_nonneg m)).symm
      _ = ENNReal.ofReal a := by rw [ha_sum]
  have hW_le : TauCeti.wassersteinEDist (ENNReal.ofReal m) P
      (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) ≤ ENNReal.ofReal ρ := by
    refine (ENNReal.rpow_le_rpow_iff hm).mp ?_
    calc TauCeti.wassersteinEDist (ENNReal.ofReal m) P
          (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) ^ m
        ≤ ENNReal.ofReal a := hsum_enn ▸ hW_bound
      _ ≤ ENNReal.ofReal (ρ ^ m) := ENNReal.ofReal_le_ofReal ha.le
      _ = ENNReal.ofReal ρ ^ m := (ENNReal.ofReal_rpow_of_nonneg hρ.le hm.le).symm
  have hint : Integrable h P := integrable_finiteProbMeasure x w h
  have hint_eq : ∫ z', h z' ∂P = b := by
    rw [integral_finiteProbMeasure x (fun p ↦ hw.nonneg p) h, Fintype.sum_prod_type]
    calc ∑ k : ι, ∑ i : Fin N, (α k * (N : ℝ)⁻¹) • h (y k i)
        = ∑ k : ι, α k * ((N : ℝ)⁻¹ * ∑ i : Fin N, h (y k i)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [smul_eq_mul]; ring
      _ = ∑ k : ι, α k * (z k).2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hz_eq k]
      _ = (∑ k : ι, α k • z k).2 := by simp [Prod.snd_sum, smul_eq_mul]
      _ = b := congrArg Prod.snd hsum
  exact ⟨P, ⟨hP_prob, hP_supp, hW_le⟩, hint, hint_eq ▸ hb⟩

end StrongDualityHelpers

private lemma hahn_banach_separating_multiplier {K : Set (ℝ × ℝ)} {b₀ ρm r : ℝ}
    (hρm_pos : 0 < ρm) (hK_conv : Convex ℝ K) (hb₀ : ((0 : ℝ), b₀) ∈ K)
    (hdisj : Disjoint {p : ℝ × ℝ | p.1 < ρm ∧ r < p.2} K) :
    ∃ η C : ℝ, 0 ≤ η ∧ η * ρm ≤ r - C ∧ ∀ p ∈ K, p.2 - η * p.1 ≤ C := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < ρm ∧ r < p.2}
  have hU_conv : Convex ℝ U :=
    ((convex_Iio ρm).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
      ((convex_Ioi r).linear_preimage (LinearMap.snd ℝ ℝ ℝ))
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd)
  obtain ⟨f, u, hfU, hfK⟩ := geometric_hahn_banach_open hU_conv hU_open hK_conv hdisj
  let c₁ : ℝ := f (1, 0)
  let c₂ : ℝ := f (0, 1)
  have hf_eval : ∀ x₁ x₂ : ℝ, f (x₁, x₂) = c₁ * x₁ + c₂ * x₂ := fun x₁ x₂ ↦ by
    have hpair : (x₁, x₂) = x₁ • ((1 : ℝ), (0 : ℝ)) + x₂ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hpair]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp [c₁, c₂]
    ring
  have hc₁_nonneg : 0 ≤ c₁ := by
    by_contra hc₁
    push Not at hc₁
    let t : ℝ := (|c₂ * (r + 1)| + |u| + 1) / (-c₁)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hc₁)
    have hlt := hfU (-t, r + 1) ⟨by linarith, by linarith⟩
    rw [hf_eval] at hlt
    have hcancel : c₁ * (-t) = |c₂ * (r + 1)| + |u| + 1 := by
      have hne : c₁ ≠ 0 := hc₁.ne
      dsimp [t]; field_simp
    linarith [neg_abs_le (c₂ * (r + 1)), le_abs_self u]
  have hc₂_nonpos : c₂ ≤ 0 := by
    by_contra hc₂
    push Not at hc₂
    let t : ℝ := (|c₂ * (r + 1)| + |u| + 1) / c₂
    have ht_pos : 0 < t := div_pos (by positivity) hc₂
    have hlt := hfU (0, r + 1 + t) ⟨hρm_pos, by linarith⟩
    rw [hf_eval] at hlt
    have hcancel : c₂ * t = |c₂ * (r + 1)| + |u| + 1 := by
      have hne : c₂ ≠ 0 := hc₂.ne'
      dsimp [t]; field_simp
    have hmul : c₁ * 0 + c₂ * (r + 1 + t) = c₂ * (r + 1) + c₂ * t := by ring
    linarith [neg_abs_le (c₂ * (r + 1)), le_abs_self u]
  have hc₂_neg : c₂ < 0 := by
    refine lt_of_le_of_ne hc₂_nonpos fun hc₂0 ↦ ?_
    have hlt := hfU (0, r + 1) ⟨hρm_pos, by linarith⟩
    have hle := hfK _ hb₀
    rw [hf_eval, hc₂0] at hlt hle
    linarith
  have hneg_c₂_pos : 0 < -c₂ := neg_pos.mpr hc₂_neg
  let η : ℝ := c₁ / (-c₂)
  have hη_nonneg : 0 ≤ η := div_nonneg hc₁_nonneg hneg_c₂_pos.le
  let C : ℝ := -u / (-c₂)
  have hη_rho : η * ρm ≤ r - C := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let t : ℝ := min (ρm / 2) (δ / (2 * (η + 1)))
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos hδ (by positivity))
    have ht_le : t ≤ δ / (2 * (η + 1)) := min_le_right _ _
    have hlt := hfU (ρm - t, r + δ / 2) ⟨by linarith, by linarith⟩
    rw [hf_eval] at hlt
    have hdiv := (div_lt_div_iff_of_pos_right hneg_c₂_pos).mpr hlt
    have hlhs : (c₁ * (ρm - t) + c₂ * (r + δ / 2)) / (-c₂) = η * (ρm - t) - (r + δ / 2) := by
      have hne : c₂ ≠ 0 := hc₂_neg.ne
      dsimp [η]; field_simp; ring
    have hrhs : u / (-c₂) = -C := by
      have hne : c₂ ≠ 0 := hc₂_neg.ne
      dsimp [C]; field_simp
    rw [hlhs, hrhs] at hdiv
    have hηt : η * t ≤ δ / 2 := by
      calc η * t ≤ η * (δ / (2 * (η + 1))) := mul_le_mul_of_nonneg_left ht_le hη_nonneg
        _ ≤ (η + 1) * (δ / (2 * (η + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = δ / 2 := by
          have hne : η + 1 ≠ 0 := by linarith
          field_simp
    linarith
  refine ⟨η, C, hη_nonneg, hη_rho, fun p hp ↦ ?_⟩
  have hle := hfK p hp
  rw [show p = (p.1, p.2) from rfl, hf_eval] at hle
  have hdiv := (div_le_div_iff_of_pos_right hneg_c₂_pos).mpr hle
  have hrhs : (c₁ * p.1 + c₂ * p.2) / (-c₂) = η * p.1 - p.2 := by
    have hne : c₂ ≠ 0 := hc₂_neg.ne
    dsimp [η]; field_simp; ring
  have hlhs : u / (-c₂) = -C := by
    have hne : c₂ ≠ 0 := hc₂_neg.ne
    dsimp [C]; field_simp
  rw [hlhs, hrhs] at hdiv
  linarith

private lemma exists_dualObj_le_of_disjoint {Ξ : Type*} [PseudoMetricSpace Ξ]
    {m ρ r : ℝ} (hm : 0 < m) (hρ : 0 < ρ) {N : ℕ} (hN : 0 < N) {S : Set Ξ} {ξ : Fin N → Ξ}
    (hξ : ∀ i : Fin N, ξ i ∈ S) {h : Ξ → ℝ}
    (hdisj : Disjoint {p : ℝ × ℝ | p.1 < ρ ^ m ∧ r < p.2}
      (convexHull ℝ
        {p : ℝ × ℝ | ∃ y : Fin N → Ξ, (∀ i, y i ∈ S) ∧
          p = ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (y i) (ξ i) ^ m,
            (N : ℝ)⁻¹ * ∑ i : Fin N, h (y i))})) :
    ∃ η : ℝ, 0 ≤ η ∧ empiricalWassersteinDualObj m S ξ ρ h η ≤ (r : EReal) := by
  let B : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | ∃ y : Fin N → Ξ, (∀ i, y i ∈ S) ∧
      p = ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (y i) (ξ i) ^ m,
        (N : ℝ)⁻¹ * ∑ i : Fin N, h (y i))}
  have hp₀_mem : ((0 : ℝ), (N : ℝ)⁻¹ * ∑ i : Fin N, h (ξ i)) ∈ convexHull ℝ B := by
    refine subset_convexHull ℝ B ⟨ξ, hξ, ?_⟩
    simp [dist_self, Real.zero_rpow hm.ne']
  obtain ⟨η, C, hη_nonneg, hη_rho, hK_bound⟩ := hahn_banach_separating_multiplier
    (Real.rpow_pos_of_pos hρ m) (convex_convexHull ℝ B) hp₀_mem hdisj
  have hB_bound : ∀ y : Fin N → Ξ, (∀ i, y i ∈ S) →
      (N : ℝ)⁻¹ * ∑ i : Fin N, (h (y i) - η * dist (y i) (ξ i) ^ m) ≤ C := by
    intro y hy
    have hmemK : ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (y i) (ξ i) ^ m,
        (N : ℝ)⁻¹ * ∑ i : Fin N, h (y i)) ∈ convexHull ℝ B :=
      subset_convexHull ℝ B ⟨y, hy, rfl⟩
    have hle := hK_bound _ hmemK
    dsimp only at hle
    simp_rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
    linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hS_ne : S.Nonempty := ⟨ξ ⟨0, hN⟩, hξ _⟩
  have hinner_ne_top : ∀ i₀ : Fin N, empiricalWassersteinInnerDual m S h η (ξ i₀) ≠ ⊤ := by
    classical
    intro i₀
    have hle_coe : empiricalWassersteinInnerDual m S h η (ξ i₀) ≤
        (((N : ℝ) * C - ∑ i ∈ Finset.univ.erase i₀, h (ξ i) : ℝ) : EReal) := by
      refine empiricalWassersteinInnerDual_le_iff.mpr fun y₀ hy₀ ↦ EReal.coe_le_coe_iff.mpr ?_
      let y : Fin N → Ξ := fun i ↦ if i = i₀ then y₀ else ξ i
      have hyS : ∀ i, y i ∈ S := fun i ↦ by dsimp [y]; split_ifs <;> [exact hy₀; exact hξ i]
      have hB := hB_bound y hyS
      have hsplit : ∑ i : Fin N, (h (y i) - η * dist (y i) (ξ i) ^ m) =
          (h y₀ - η * dist y₀ (ξ i₀) ^ m) + ∑ i ∈ Finset.univ.erase i₀, h (ξ i) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [y]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [y, hne, dist_self, Real.zero_rpow hm.ne']
      rw [hsplit] at hB
      have hmul := (mul_le_mul_iff_right₀ hN_pos).mpr hB
      have hcancel : (N : ℝ) * ((N : ℝ)⁻¹ * ((h y₀ - η * dist y₀ (ξ i₀) ^ m) +
          ∑ i ∈ Finset.univ.erase i₀, h (ξ i))) =
          (h y₀ - η * dist y₀ (ξ i₀) ^ m) + ∑ i ∈ Finset.univ.erase i₀, h (ξ i) := by
        field_simp
      linarith
    exact (hle_coe.trans_lt (EReal.coe_lt_top _)).ne
  let g : Fin N → ℝ := fun i ↦ (empiricalWassersteinInnerDual m S h η (ξ i)).toReal
  have hg_coe : ∀ i : Fin N, ((g i : ℝ) : EReal) = empiricalWassersteinInnerDual m S h η (ξ i) :=
    fun i ↦ EReal.coe_toReal (hinner_ne_top i)
      (empiricalWassersteinInnerDual_ne_bot hS_ne h η (ξ i))
  have hg_sum : (N : ℝ)⁻¹ * ∑ i : Fin N, g i ≤ C := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hex : ∀ i : Fin N, ∃ yᵢ ∈ S, g i - δ < h yᵢ - η * dist yᵢ (ξ i) ^ m := by
      intro i
      have hlt : ((g i - δ : ℝ) : EReal) < ⨆ y ∈ S, ((h y - η * dist y (ξ i) ^ m : ℝ) : EReal) :=
        (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_eq (hg_coe i)
      obtain ⟨yᵢ, hyᵢ, hyᵢ_lt⟩ := by
        simpa only [lt_iSup_iff] using hlt
      exact ⟨yᵢ, hyᵢ, EReal.coe_lt_coe_iff.mp hyᵢ_lt⟩
    choose y hyS hy_lt using hex
    have hsum_lt : ∑ i : Fin N, (g i - δ) < ∑ i : Fin N, (h (y i) - η * dist (y i) (ξ i) ^ m) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i _ ↦ hy_lt i
    have havg_lt : (N : ℝ)⁻¹ * ∑ i : Fin N, (g i - δ) < C :=
      (mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hN_pos)).trans_le (hB_bound y hyS)
    have hrewrite : (N : ℝ)⁻¹ * ∑ i : Fin N, (g i - δ) = (N : ℝ)⁻¹ * ∑ i : Fin N, g i - δ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]
      congr 1
      field_simp
    linarith
  have hdual_eq : empiricalWassersteinDualObj m S ξ ρ h η =
      ((η * ρ ^ m + (N : ℝ)⁻¹ * ∑ i : Fin N, g i : ℝ) : EReal) := by
    rw [empiricalWassersteinDualObj_def]
    simp_rw [← hg_coe]
    rw [← EReal.coe_finsetSum, ← EReal.coe_mul, ← EReal.coe_add]
  refine ⟨η, hη_nonneg, ?_⟩
  rw [hdual_eq]
  exact EReal.coe_le_coe_iff.mpr (by linarith)

variable {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
  [SecondCountableTopology Ξ] [MeasurableSingletonClass Ξ]

/-- **Strong empirical `m`-Wasserstein duality** for `0 < ρ`, `0 < m`, `0 < N`, and sample
points in `S`: the worst-case expectation over the empirical `m`-Wasserstein ball equals the dual
infimum over `η ≥ 0`, with no measurability or continuity assumptions on `h` or `S`. -/
theorem empiricalWassersteinPrimalVal_eq_iInf_dual {m ρ : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    {N : ℕ} (hN : 0 < N) {S : Set Ξ} (ξ : Fin N → Ξ) (hξ : ∀ i : Fin N, ξ i ∈ S)
    (h : Ξ → ℝ) :
    empiricalWassersteinPrimalVal (ENNReal.ofReal m) S ξ ρ h =
      ⨅ (η : ℝ) (_ : 0 ≤ η), empiricalWassersteinDualObj m S ξ ρ h η := by
  refine le_antisymm (empiricalWassersteinPrimalVal_le_iInf_dual hm hρ.le hN S ξ h) ?_
  by_contra! hlt
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < ρ ^ m ∧ r < p.2}
  let K : Set (ℝ × ℝ) := convexHull ℝ
    {p : ℝ × ℝ | ∃ y : Fin N → Ξ, (∀ i, y i ∈ S) ∧
      p = ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (y i) (ξ i) ^ m,
        (N : ℝ)⁻¹ * ∑ i : Fin N, h (y i))}
  by_cases hmeet : (U ∩ K).Nonempty
  · obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := hmeet
    obtain ⟨P, hP, hint, hP_gt⟩ :=
      exists_ball_mem_gt_of_mem_convexHull_inter hm hρ hN ha hb hab
    have hcontr : (r : EReal) < empiricalWassersteinPrimalVal (ENNReal.ofReal m) S ξ ρ h :=
      (EReal.coe_lt_coe_iff.mpr hP_gt).trans_le (le_empiricalWassersteinPrimalVal hP hint)
    exact not_lt_of_ge hr_gt.le hcontr
  · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hmeet
    obtain ⟨η, hη, hdual_le⟩ := exists_dualObj_le_of_disjoint hm hρ hN hξ hmeet
    have hcontr : (⨅ (η' : ℝ) (_ : 0 ≤ η'), empiricalWassersteinDualObj m S ξ ρ h η') ≤
        (r : EReal) :=
      (iInf₂_le η hη).trans hdual_le
    exact not_lt_of_ge hcontr hr_lt

end StrongDuality

/-! ### 4. Complementary Slackness Discrete Primal Recovery -/

section PrimalRecovery

variable {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
  [SecondCountableTopology Ξ] [MeasurableSingletonClass Ξ]

/-- **Complementary slackness discrete primal recovery**: given `0 ≤ ρ`, `0 < m`, `0 < N`,
a multiplier `ηStar ≥ 0`, and pointwise inner-dual maximizers `yStar i ∈ S` satisfying
feasibility and complementary slackness, the empirical probability measure on `yStar` belongs to
the ambiguity ball, integrates `h`, attains both the primal supremum and the dual infimum, and
witnesses zero duality gap (even when `ρ = 0`). -/
theorem empiricalWasserstein_primal_recovery {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    {N : ℕ} (hN : 0 < N) {S : Set Ξ} {ξ yStar : Fin N → Ξ} {h : Ξ → ℝ} {ηStar : ℝ}
    (hηStar : 0 ≤ ηStar) (hyStar : ∀ i : Fin N, yStar i ∈ S)
    (hmax : ∀ i y, y ∈ S →
      h y - ηStar * dist y (ξ i) ^ m ≤ h (yStar i) - ηStar * dist (yStar i) (ξ i) ^ m)
    (hfeas : (N : ℝ)⁻¹ * ∑ i, dist (yStar i) (ξ i) ^ m ≤ ρ ^ m)
    (hcs : ηStar * (ρ ^ m - (N : ℝ)⁻¹ * ∑ i, dist (yStar i) (ξ i) ^ m) = 0) :
    let Q : Measure Ξ := (TauCeti.Probability.empiricalFiniteMeasure yStar : Measure Ξ)
    Q ∈ ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal m) S ξ ρ ∧
      Integrable h Q ∧
      ((∫ x, h x ∂Q : ℝ) : EReal) = empiricalWassersteinDualObj m S ξ ρ h ηStar ∧
      ((∫ x, h x ∂Q : ℝ) : EReal) =
        empiricalWassersteinPrimalVal (ENNReal.ofReal m) S ξ ρ h ∧
      empiricalWassersteinPrimalVal (ENNReal.ofReal m) S ξ ρ h =
        ⨅ (η : ℝ) (_ : 0 ≤ η), empiricalWassersteinDualObj m S ξ ρ h η := by
  classical
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let Q : Measure Ξ := (TauCeti.Probability.empiricalFiniteMeasure yStar : Measure Ξ)
  let w : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
  have hw : IsWeightVec w := by
    simpa [w] using (isWeightVec_uniform (ι := Fin N))
  have hQ_eq : Q = finiteProbMeasure yStar w := empiricalFiniteMeasure_eq_finiteProbMeasure hN yStar
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  have hQ_supp : Q Sᶜ = 0 := by
    rw [hQ_eq, finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hyStar i)), mul_zero]
  let W : Fin N → Fin N → ℝ := fun i j ↦ if i = j then w i else 0
  have hW : IsDiscreteCoupling w w W := isDiscreteCoupling_diag fun i ↦ hw.nonneg i
  have hq0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hq_top : ENNReal.ofReal m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_real : (ENNReal.ofReal m).toReal = m := ENNReal.toReal_ofReal hm.le
  have hW_bound := wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    hq0 hq_top yStar ξ hW
  rw [hq_real, ← hQ_eq, ← empiricalFiniteMeasure_eq_finiteProbMeasure hN ξ] at hW_bound
  have hsum_enn :
      (∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (W i j) * edist (yStar i) (ξ j) ^ m) =
        ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (yStar i) (ξ i) ^ m) := by
    have hrow : ∀ i : Fin N,
        (∑ j : Fin N, ENNReal.ofReal (W i j) * edist (yStar i) (ξ j) ^ m) =
          ENNReal.ofReal ((N : ℝ)⁻¹ * dist (yStar i) (ξ i) ^ m) := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp only [W, w, ↓reduceIte, edist_dist]
        rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg hm.le,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N))]
      · intro j _ hij
        simp [W, hij.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    calc (∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (W i j) * edist (yStar i) (ξ j) ^ m)
        = ∑ i : Fin N, ENNReal.ofReal ((N : ℝ)⁻¹ * dist (yStar i) (ξ i) ^ m) :=
          Finset.sum_congr rfl fun i _ ↦ hrow i
      _ = ENNReal.ofReal (∑ i : Fin N, (N : ℝ)⁻¹ * dist (yStar i) (ξ i) ^ m) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
              (Real.rpow_nonneg dist_nonneg m)).symm
      _ = ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (yStar i) (ξ i) ^ m) := by
          rw [← Finset.mul_sum]
  have hQ_dist : TauCeti.wassersteinEDist (ENNReal.ofReal m) Q
      (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) ≤ ENNReal.ofReal ρ := by
    refine (ENNReal.rpow_le_rpow_iff hm).mp ?_
    calc TauCeti.wassersteinEDist (ENNReal.ofReal m) Q
          (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) ^ m
        ≤ ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (yStar i) (ξ i) ^ m) :=
          hsum_enn ▸ hW_bound
      _ ≤ ENNReal.ofReal (ρ ^ m) := ENNReal.ofReal_le_ofReal hfeas
      _ = ENNReal.ofReal ρ ^ m := (ENNReal.ofReal_rpow_of_nonneg hρ hm.le).symm
  have hQ_mem : Q ∈ ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal m) S ξ ρ :=
    ⟨hQ_prob, hQ_supp, hQ_dist⟩
  have hQ_int : Integrable h Q := by
    rw [hQ_eq]
    exact integrable_finiteProbMeasure yStar w h
  have hinner_eq : ∀ i : Fin N, empiricalWassersteinInnerDual m S h ηStar (ξ i) =
      ((h (yStar i) - ηStar * dist (yStar i) (ξ i) ^ m : ℝ) : EReal) := fun i ↦
    le_antisymm
      (empiricalWassersteinInnerDual_le_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr (hmax i y hy))
      (le_empiricalWassersteinInnerDual (hyStar i))
  have hQ_dual : ((∫ x, h x ∂Q : ℝ) : EReal) = empiricalWassersteinDualObj m S ξ ρ h ηStar := by
    have hint_Q : ∫ x, h x ∂Q = (N : ℝ)⁻¹ * ∑ i : Fin N, h (yStar i) := by
      dsimp only [Q]
      rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
      simp [Fintype.card_fin, smul_eq_mul]
    rw [empiricalWassersteinDualObj_def]
    simp_rw [hinner_eq]
    rw [← EReal.coe_finsetSum, ← EReal.coe_mul, ← EReal.coe_add, hint_Q]
    congr 1
    simp_rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
    linarith
  have hle_primal : ((∫ x, h x ∂Q : ℝ) : EReal) ≤
      empiricalWassersteinPrimalVal (ENNReal.ofReal m) S ξ ρ h :=
    le_empiricalWassersteinPrimalVal hQ_mem hQ_int
  have hle_inf : empiricalWassersteinPrimalVal (ENNReal.ofReal m) S ξ ρ h ≤
      ⨅ (η : ℝ) (_ : 0 ≤ η), empiricalWassersteinDualObj m S ξ ρ h η :=
    empiricalWassersteinPrimalVal_le_iInf_dual hm hρ hN S ξ h
  have hinf_le : (⨅ (η : ℝ) (_ : 0 ≤ η), empiricalWassersteinDualObj m S ξ ρ h η) ≤
      ((∫ x, h x ∂Q : ℝ) : EReal) :=
    (iInf₂_le ηStar hηStar).trans_eq hQ_dual.symm
  exact ⟨hQ_mem, hQ_int, hQ_dual, le_antisymm hle_primal (hle_inf.trans hinf_le),
    le_antisymm hle_inf (hinf_le.trans hle_primal)⟩

end PrimalRecovery

/-! ### 5. Non-Vacuity and Zero-Radius Sharpness Witnesses -/

section Witnesses

/-- Non-trivial positive strong duality witness on `ℝ`: for `m = 2`, `ρ = 1`, two zero samples
`ξ = ![0, 0]`, `S = Set.univ`, and `h x = x`, the worst-case distribution is `δ_1 ≠ δ_0` and
both the primal supremum and dual infimum equal `1`. -/
private theorem empiricalWasserstein_strong_duality_witness_real :
    let ξ : Fin 2 → ℝ := ![0, 0]
    let h : ℝ → ℝ := fun x ↦ x
    let Q : Measure ℝ := (TauCeti.Probability.empiricalFiniteMeasure (![1, 1] : Fin 2 → ℝ) :
      Measure ℝ)
    Q ∈ ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal 2) Set.univ ξ 1 ∧
      Q ≠ (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure ℝ) ∧
      ((∫ x, h x ∂Q : ℝ) : EReal) = (1 : EReal) ∧
      empiricalWassersteinPrimalVal (ENNReal.ofReal 2) Set.univ ξ 1 h = (1 : EReal) ∧
      (⨅ (η : ℝ) (_ : 0 ≤ η), empiricalWassersteinDualObj 2 Set.univ ξ 1 h η) = (1 : EReal) := by
  intro ξ h Q
  let yStar : Fin 2 → ℝ := ![1, 1]
  have hrec := empiricalWasserstein_primal_recovery (Ξ := ℝ) (m := 2) (ρ := 1) (N := 2)
    (by norm_num) (by norm_num) (by norm_num) (S := Set.univ) (ξ := ξ) (yStar := yStar)
    (h := h) (ηStar := 1 / 2) (by norm_num) (fun _ ↦ Set.mem_univ _)
    (fun i y _ ↦ by
      fin_cases i <;>
        simp [ξ, yStar, h] <;>
        nlinarith [sq_nonneg (y - 1)])
    (by simp [Fin.sum_univ_two, ξ, yStar, Real.dist_eq]; norm_num)
    (by simp [Fin.sum_univ_two, ξ, yStar, Real.dist_eq]; norm_num)
  rcases hrec with ⟨hQ_mem, _, hQ_dual, hQ_primal, hstrong⟩
  have hQ_int : ((∫ x, h x ∂Q : ℝ) : EReal) = (1 : EReal) := by
    have hval : ∫ x, h x ∂Q = 1 := by
      dsimp only [Q]
      rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
      simp [h, Fin.sum_univ_two]
      norm_num
    simp [hval]
  have hne : Q ≠ (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure ℝ) := by
    intro heq
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ {(1 : ℝ)}) heq
    dsimp only [Q] at h1
    rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
      TauCeti.Probability.empiricalFiniteMeasure_toMeasure] at h1
    simp [ξ, Fin.sum_univ_two, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ))] at h1
  exact ⟨hQ_mem, hne, hQ_int, hQ_primal.symm.trans hQ_int,
    hstrong.symm.trans (hQ_primal.symm.trans hQ_int)⟩

/-- Zero-radius sharpness counterexample on `ℝ`: for `ξ = ![0] : Fin 1 → ℝ`, `S = Set.univ`,
`m = 2`, `ρ = 0`, and `h = Real.exp`, the primal worst-case value equals `(1 : EReal)`, while the
dual infimum collapses to `⊤`, showing that `0 < ρ` is sharp for strong duality. -/
private theorem empiricalWasserstein_duality_gap_zero_radius_witness :
    empiricalWassersteinPrimalVal (ENNReal.ofReal 2) Set.univ (![0] : Fin 1 → ℝ) 0 Real.exp =
      (1 : EReal) ∧
    (⨅ (η : ℝ) (_ : 0 ≤ η),
      empiricalWassersteinDualObj 2 Set.univ (![0] : Fin 1 → ℝ) 0 Real.exp η) = ⊤ := by
  let ξ : Fin 1 → ℝ := ![0]
  let μ₀ : Measure ℝ := (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure ℝ)
  have hball : ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal 2) Set.univ ξ 0 =
      {μ₀} :=
    empiricalWassersteinBall_zero_eq_singleton (ENNReal.ofReal 2) Set.univ ξ
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne' (by norm_num) (fun _ ↦ Set.mem_univ _)
  have hμ₀_eq : μ₀ = Measure.dirac (0 : ℝ) := by
    rw [show μ₀ = (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure ℝ) from rfl,
      TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
    simp [ξ]
  have hprimal :
      empiricalWassersteinPrimalVal (ENNReal.ofReal 2) Set.univ ξ 0 Real.exp = (1 : EReal) := by
    refine le_antisymm (empiricalWassersteinPrimalVal_le fun P hP _ ↦ ?_) ?_
    · rw [hball, Set.mem_singleton_iff] at hP
      rw [hP, hμ₀_eq, integral_dirac, Real.exp_zero]
      exact le_rfl
    · have hmem : μ₀ ∈ ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal 2) Set.univ ξ 0 :=
        hball ▸ Set.mem_singleton μ₀
      have hint : Integrable Real.exp μ₀ := by
        rw [hμ₀_eq]
        exact integrable_dirac (by simp)
      have hle := le_empiricalWassersteinPrimalVal hmem hint
      simpa [hμ₀_eq, integral_dirac, Real.exp_zero] using hle
  have hdual_top : ∀ η : ℝ, empiricalWassersteinDualObj 2 Set.univ ξ 0 Real.exp η = ⊤ := by
    intro η
    refine empiricalWassersteinDualObj_eq_top_of_innerDual_eq_top
      (Set.univ_nonempty) (by norm_num) ξ 0 Real.exp η (i₀ := 0) ?_
    refine (EReal.eq_top_iff_forall_lt _).mpr fun M ↦ ?_
    let y : ℝ := max 6 (6 * (|η| + |M| + 1))
    have hy_ge6 : 6 ≤ y := le_max_left _ _
    have hy_nonneg : 0 ≤ y := by linarith
    have hy_bound : |η| + |M| + 1 ≤ y / 6 := by
      have := le_max_right (6 : ℝ) (6 * (|η| + |M| + 1))
      linarith
    have hy_sq : 1 ≤ y ^ 2 := by nlinarith
    have hexp : y ^ 3 / 6 ≤ Real.exp y := by
      have hsum := Real.sum_le_exp_of_nonneg hy_nonneg 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      have h3 : Nat.factorial 3 = 6 := by decide
      rw [h3] at hsum
      nlinarith [sq_nonneg y]
    have hdist : dist y (ξ 0) ^ (2 : ℝ) = y ^ 2 := by
      simp [ξ, abs_of_nonneg hy_nonneg]
    have hη_le : η * y ^ 2 ≤ |η| * y ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self η) (sq_nonneg y)
    have hM_lt : M < (|M| + 1) * y ^ 2 := by
      have : |M| + 1 ≤ (|M| + 1) * y ^ 2 := by nlinarith [abs_nonneg M]
      linarith [le_abs_self M]
    have hprod : (|η| + |M| + 1) * y ^ 2 ≤ y ^ 3 / 6 := by
      have h1 : (|η| + |M| + 1) * y ^ 2 ≤ (y / 6) * y ^ 2 :=
        mul_le_mul_of_nonneg_right hy_bound (sq_nonneg y)
      linarith
    have hgt : M < Real.exp y - η * dist y (ξ 0) ^ (2 : ℝ) := by
      rw [hdist]
      nlinarith
    exact (EReal.coe_lt_coe_iff.mpr hgt).trans_le
      (le_empiricalWassersteinInnerDual (Set.mem_univ y))
  change empiricalWassersteinPrimalVal (ENNReal.ofReal 2) Set.univ ξ 0 Real.exp = (1 : EReal) ∧
    (⨅ (η : ℝ) (_ : 0 ≤ η), empiricalWassersteinDualObj 2 Set.univ ξ 0 Real.exp η) = ⊤
  refine ⟨hprimal, ?_⟩
  simp [hdual_top]

end Witnesses

end PaperLib.Optimization
