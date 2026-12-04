module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.Real

import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Pessimistic and Optimistic Bilevel Hyperobjectives

This module develops the foundational theory of the lower-level minimizer correspondence and the
associated pessimistic and optimistic hyperobjectives for parametric bilevel optimization problems
of the form
\[
  \varphi_{\mathrm{pess}}(\theta)
  = \sup_{x \in S(\theta)} f(\theta, x),
  \qquad
  \varphi_{\mathrm{opt}}(\theta)
  = \inf_{x \in S(\theta)} f(\theta, x),
\]
where $S(\theta) = \arg\min_{x \in X} g(\theta, x)$ is the set of global minimizers of a
lower-level objective $g(\theta, \cdot) : X \to \mathbb{R}$.

## Main definitions

- `Optimization.Bilevel.lowerMinimizerSet`: the lower-level global minimizer set $S(\theta)$.
- `Optimization.Bilevel.pessimisticHyperObj`: the pessimistic hyperobjective
  $\sup_{x \in S(\theta)} f(\theta, x)$.
- `Optimization.Bilevel.optimisticHyperObj`: the optimistic hyperobjective
  $\inf_{x \in S(\theta)} f(\theta, x)$.

## Main results

- `Optimization.Bilevel.isClosed_lowerMinimizerSet`: continuity of $g(\theta, \cdot)$ implies
  closedness of $S(\theta)$.
- `Optimization.Bilevel.exists_mem_lowerMinimizerSet_eq_pessimisticHyperObj` and
  `Optimization.Bilevel.exists_mem_lowerMinimizerSet_eq_optimisticHyperObj`: Weierstrass
  attainment of the pessimistic and optimistic hyperobjectives over compact nonempty $S(\theta)$.
- `Optimization.Bilevel.abs_pessimisticHyperObj_sub_le_of_hausdorffDist` and
  `Optimization.Bilevel.abs_optimisticHyperObj_sub_le_of_hausdorffDist`: quantitative Lipschitz
  stability with respect to parameter perturbations and the Hausdorff distance between lower-level
  solution sets.
- `Optimization.Bilevel.exists_nonSingleton_pessimisticHyperObj_strict_lt`: non-degenerate witness
  with a multi-valued lower-level minimizer set exhibiting a strict gap between the optimistic and
  pessimistic hyperobjectives.
-/

namespace Optimization.Bilevel

public section

/-! ### Lower-level minimizer correspondence -/

/-- The set of global minimizers of the lower-level objective `g θ : X → ℝ`. -/
def lowerMinimizerSet {Θ X : Type*} (g : Θ → X → ℝ) (θ : Θ) : Set X :=
  {x | IsMinOn (g θ) Set.univ x}

/-- Definitional unfolding of `lowerMinimizerSet`. -/
theorem lowerMinimizerSet_def {Θ X : Type*} (g : Θ → X → ℝ) (θ : Θ) :
    lowerMinimizerSet g θ = {x | IsMinOn (g θ) Set.univ x} := by
  rfl

/-- Membership in `lowerMinimizerSet g θ` is global minimality of `g θ`. -/
@[simp]
theorem mem_lowerMinimizerSet_iff {Θ X : Type*} {g : Θ → X → ℝ} {θ : Θ} {x : X} :
    x ∈ lowerMinimizerSet g θ ↔ ∀ y, g θ x ≤ g θ y := by
  simp [lowerMinimizerSet_def, IsMinOn, IsMinFilter]

/-- Any two elements of the lower-level minimizer set achieve the same lower-level value. -/
theorem g_eq_of_mem_lowerMinimizerSet {Θ X : Type*} {g : Θ → X → ℝ} {θ : Θ} {x₁ x₂ : X}
    (h₁ : x₁ ∈ lowerMinimizerSet g θ) (h₂ : x₂ ∈ lowerMinimizerSet g θ) :
    g θ x₁ = g θ x₂ :=
  le_antisymm (mem_lowerMinimizerSet_iff.mp h₁ x₂) (mem_lowerMinimizerSet_iff.mp h₂ x₁)

/-- Given a witness `x₀ ∈ lowerMinimizerSet g θ`, another point lies in the minimizer set if and
only if it attains the same lower-level value `g θ x₀`. -/
theorem mem_lowerMinimizerSet_iff_eq {Θ X : Type*} {g : Θ → X → ℝ} {θ : Θ} {x₀ x : X}
    (hx₀ : x₀ ∈ lowerMinimizerSet g θ) :
    x ∈ lowerMinimizerSet g θ ↔ g θ x = g θ x₀ := by
  constructor
  · intro hx
    exact g_eq_of_mem_lowerMinimizerSet hx hx₀
  · intro hEq
    rw [mem_lowerMinimizerSet_iff]
    intro y
    rw [hEq]
    exact mem_lowerMinimizerSet_iff.mp hx₀ y

/-- Given a witness `x₀ ∈ lowerMinimizerSet g θ`, the minimizer set is the level set
`{x | g θ x = g θ x₀}`. -/
theorem lowerMinimizerSet_eq_iff {Θ X : Type*} {g : Θ → X → ℝ} {θ : Θ} {x₀ : X}
    (hx₀ : x₀ ∈ lowerMinimizerSet g θ) :
    lowerMinimizerSet g θ = {x | g θ x = g θ x₀} := by
  ext x
  exact mem_lowerMinimizerSet_iff_eq hx₀

/-- Shifting the lower-level objective by a parameter-dependent constant leaves the minimizer set
unchanged. -/
theorem lowerMinimizerSet_add_const {Θ X : Type*} (g : Θ → X → ℝ) (c : Θ → ℝ) (θ : Θ) :
    lowerMinimizerSet (fun t x ↦ g t x + c t) θ = lowerMinimizerSet g θ := by
  ext x
  simp only [mem_lowerMinimizerSet_iff, add_le_add_iff_right]

/-- Scaling the lower-level objective by a strictly positive factor leaves the minimizer set
unchanged. -/
theorem lowerMinimizerSet_mul_pos {Θ X : Type*} (g : Θ → X → ℝ) {α : ℝ} (hα : 0 < α) (θ : Θ) :
    lowerMinimizerSet (fun t x ↦ α * g t x) θ = lowerMinimizerSet g θ := by
  ext x
  simp only [mem_lowerMinimizerSet_iff, mul_le_mul_iff_right₀ hα]

/-- If `g θ` is continuous, then its global minimizer set `lowerMinimizerSet g θ` is closed. -/
theorem isClosed_lowerMinimizerSet {Θ X : Type*} [TopologicalSpace X] {g : Θ → X → ℝ} {θ : Θ}
    (hg : Continuous (g θ)) : IsClosed (lowerMinimizerSet g θ) := by
  have hEq : lowerMinimizerSet g θ = ⋂ y : X, {x : X | g θ x ≤ g θ y} := by
    ext x
    simp [mem_lowerMinimizerSet_iff]
  rw [hEq]
  exact isClosed_iInter fun y ↦ isClosed_le hg continuous_const

/-- If `g θ` is continuous and its minimizer set is contained in a compact set `K`, then the
minimizer set is compact. -/
theorem isCompact_lowerMinimizerSet_of_subset {Θ X : Type*} [TopologicalSpace X] {g : Θ → X → ℝ}
    {θ : Θ} {K : Set X} (hK : IsCompact K) (hg : Continuous (g θ))
    (hsub : lowerMinimizerSet g θ ⊆ K) : IsCompact (lowerMinimizerSet g θ) :=
  hK.of_isClosed_subset (isClosed_lowerMinimizerSet hg) hsub

/-- On a compact nonempty space, a continuous lower-level objective has a nonempty minimizer set. -/
theorem nonempty_lowerMinimizerSet_of_compactSpace {Θ X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {g : Θ → X → ℝ} {θ : Θ} (hg : Continuous (g θ)) :
    (lowerMinimizerSet g θ).Nonempty := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  exact ⟨x, by simpa [lowerMinimizerSet_def] using hx⟩

/-! ### Pessimistic and optimistic hyperobjectives -/

/-- The pessimistic hyperobjective `φ_pess(θ) = sup_{x ∈ S(θ)} f(θ, x)` of a bilevel problem. -/
noncomputable def pessimisticHyperObj {Θ X : Type*} (f g : Θ → X → ℝ) (θ : Θ) : ℝ :=
  sSup (f θ '' lowerMinimizerSet g θ)

/-- Definitional unfolding of `pessimisticHyperObj`. -/
theorem pessimisticHyperObj_def {Θ X : Type*} (f g : Θ → X → ℝ) (θ : Θ) :
    pessimisticHyperObj f g θ = sSup (f θ '' lowerMinimizerSet g θ) := by
  rfl

/-- The optimistic hyperobjective `φ_opt(θ) = inf_{x ∈ S(θ)} f(θ, x)` of a bilevel problem. -/
noncomputable def optimisticHyperObj {Θ X : Type*} (f g : Θ → X → ℝ) (θ : Θ) : ℝ :=
  sInf (f θ '' lowerMinimizerSet g θ)

/-- Definitional unfolding of `optimisticHyperObj`. -/
theorem optimisticHyperObj_def {Θ X : Type*} (f g : Θ → X → ℝ) (θ : Θ) :
    optimisticHyperObj f g θ = sInf (f θ '' lowerMinimizerSet g θ) := by
  rfl

/-- Every lower-level minimizer yields a lower bound on the pessimistic hyperobjective when the
upper-level image is bounded above. -/
theorem le_pessimisticHyperObj {Θ X : Type*} {f g : Θ → X → ℝ} {θ : Θ} {x : X}
    (hbdd : BddAbove (f θ '' lowerMinimizerSet g θ)) (hx : x ∈ lowerMinimizerSet g θ) :
    f θ x ≤ pessimisticHyperObj f g θ := by
  rw [pessimisticHyperObj_def]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- A uniform upper bound on `f θ` over a nonempty lower-level minimizer set bounds the pessimistic
hyperobjective from above. -/
theorem pessimisticHyperObj_le {Θ X : Type*} {f g : Θ → X → ℝ} {θ : Θ} {M : ℝ}
    (hne : (lowerMinimizerSet g θ).Nonempty)
    (hM : ∀ x ∈ lowerMinimizerSet g θ, f θ x ≤ M) :
    pessimisticHyperObj f g θ ≤ M := by
  rw [pessimisticHyperObj_def]
  exact csSup_le (hne.image (f θ)) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- Every lower-level minimizer yields an upper bound on the optimistic hyperobjective when the
upper-level image is bounded below. -/
theorem optimisticHyperObj_le {Θ X : Type*} {f g : Θ → X → ℝ} {θ : Θ} {x : X}
    (hbdd : BddBelow (f θ '' lowerMinimizerSet g θ)) (hx : x ∈ lowerMinimizerSet g θ) :
    optimisticHyperObj f g θ ≤ f θ x := by
  rw [optimisticHyperObj_def]
  exact csInf_le hbdd ⟨x, hx, rfl⟩

/-- A uniform lower bound on `f θ` over a nonempty lower-level minimizer set bounds the optimistic
hyperobjective from below. -/
theorem le_optimisticHyperObj {Θ X : Type*} {f g : Θ → X → ℝ} {θ : Θ} {m : ℝ}
    (hne : (lowerMinimizerSet g θ).Nonempty)
    (hm : ∀ x ∈ lowerMinimizerSet g θ, m ≤ f θ x) :
    m ≤ optimisticHyperObj f g θ := by
  rw [optimisticHyperObj_def]
  exact le_csInf (hne.image (f θ)) (by rintro _ ⟨x, hx, rfl⟩; exact hm x hx)

/-- The optimistic hyperobjective never exceeds the pessimistic hyperobjective whenever the
lower-level minimizer set is nonempty and the upper-level image is bounded. -/
theorem optimisticHyperObj_le_pessimisticHyperObj {Θ X : Type*} {f g : Θ → X → ℝ} {θ : Θ}
    (hne : (lowerMinimizerSet g θ).Nonempty)
    (hbddBelow : BddBelow (f θ '' lowerMinimizerSet g θ))
    (hbddAbove : BddAbove (f θ '' lowerMinimizerSet g θ)) :
    optimisticHyperObj f g θ ≤ pessimisticHyperObj f g θ := by
  obtain ⟨x, hx⟩ := hne
  exact (optimisticHyperObj_le hbddBelow hx).trans (le_pessimisticHyperObj hbddAbove hx)

/-- Duality between optimistic and pessimistic hyperobjectives under negation of the upper-level
objective. -/
theorem optimisticHyperObj_eq_neg_pessimisticHyperObj {Θ X : Type*} (f g : Θ → X → ℝ) (θ : Θ) :
    optimisticHyperObj f g θ = -pessimisticHyperObj (fun t x ↦ -f t x) g θ := by
  rw [optimisticHyperObj_def, pessimisticHyperObj_def, Real.sInf_def]
  congr 2
  ext r
  simp only [Set.mem_image, Set.mem_neg]
  constructor
  · rintro ⟨x, hx, hEq⟩
    exact ⟨x, hx, by linarith⟩
  · rintro ⟨x, hx, hEq⟩
    exact ⟨x, hx, by linarith⟩

/-- Dual negation identity expressing the pessimistic hyperobjective via the optimistic one. -/
theorem pessimisticHyperObj_eq_neg_optimisticHyperObj {Θ X : Type*} (f g : Θ → X → ℝ) (θ : Θ) :
    pessimisticHyperObj f g θ = -optimisticHyperObj (fun t x ↦ -f t x) g θ := by
  have h := optimisticHyperObj_eq_neg_pessimisticHyperObj (fun t x ↦ -f t x) g θ
  have hfn : (fun t x ↦ -(-f t x)) = f := by
    funext t x
    exact neg_neg (f t x)
  rw [hfn] at h
  linarith

/-- Pointwise monotonicity of the pessimistic hyperobjective in the upper-level objective. -/
theorem pessimisticHyperObj_mono {Θ X : Type*} {f₁ f₂ g : Θ → X → ℝ} {θ : Θ}
    (hne : (lowerMinimizerSet g θ).Nonempty)
    (hbdd₂ : BddAbove (f₂ θ '' lowerMinimizerSet g θ))
    (hle : ∀ x ∈ lowerMinimizerSet g θ, f₁ θ x ≤ f₂ θ x) :
    pessimisticHyperObj f₁ g θ ≤ pessimisticHyperObj f₂ g θ :=
  pessimisticHyperObj_le hne fun x hx ↦
    (hle x hx).trans (le_pessimisticHyperObj hbdd₂ hx)

/-- Pointwise monotonicity of the optimistic hyperobjective in the upper-level objective. -/
theorem optimisticHyperObj_mono {Θ X : Type*} {f₁ f₂ g : Θ → X → ℝ} {θ : Θ}
    (hne : (lowerMinimizerSet g θ).Nonempty)
    (hbdd₁ : BddBelow (f₁ θ '' lowerMinimizerSet g θ))
    (hle : ∀ x ∈ lowerMinimizerSet g θ, f₁ θ x ≤ f₂ θ x) :
    optimisticHyperObj f₁ g θ ≤ optimisticHyperObj f₂ g θ :=
  le_optimisticHyperObj hne fun x hx ↦
    (optimisticHyperObj_le hbdd₁ hx).trans (hle x hx)

/-- Shifting the upper-level objective by a constant shifts the pessimistic hyperobjective by the
same constant. -/
theorem pessimisticHyperObj_add_const {Θ X : Type*} {f g : Θ → X → ℝ} {θ : Θ} (c : ℝ)
    (hne : (lowerMinimizerSet g θ).Nonempty)
    (hbdd : BddAbove (f θ '' lowerMinimizerSet g θ)) :
    pessimisticHyperObj (fun t x ↦ f t x + c) g θ = pessimisticHyperObj f g θ + c := by
  apply le_antisymm
  · refine pessimisticHyperObj_le hne fun x hx ↦ ?_
    have hle := le_pessimisticHyperObj hbdd hx
    linarith
  · have hbdd' : BddAbove ((fun t x ↦ f t x + c) θ '' lowerMinimizerSet g θ) := by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨M + c, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hxM : f θ x ≤ M := hM ⟨x, hx, rfl⟩
      linarith
    have hle : pessimisticHyperObj f g θ ≤ pessimisticHyperObj (fun t x ↦ f t x + c) g θ - c := by
      refine pessimisticHyperObj_le hne fun x hx ↦ ?_
      have hxle := le_pessimisticHyperObj (f := fun t x ↦ f t x + c) hbdd' hx
      linarith
    linarith

/-- If the lower-level minimizer set is a singleton `{x₀}`, the pessimistic hyperobjective equals
`f θ x₀`. -/
theorem pessimisticHyperObj_of_singleton {Θ X : Type*} {f g : Θ → X → ℝ} {θ : Θ} {x₀ : X}
    (hS : lowerMinimizerSet g θ = {x₀}) :
    pessimisticHyperObj f g θ = f θ x₀ := by
  rw [pessimisticHyperObj_def, hS, Set.image_singleton, csSup_singleton]

/-- If the lower-level minimizer set is a singleton `{x₀}`, the optimistic hyperobjective equals
`f θ x₀`. -/
theorem optimisticHyperObj_of_singleton {Θ X : Type*} {f g : Θ → X → ℝ} {θ : Θ} {x₀ : X}
    (hS : lowerMinimizerSet g θ = {x₀}) :
    optimisticHyperObj f g θ = f θ x₀ := by
  rw [optimisticHyperObj_def, hS, Set.image_singleton, csInf_singleton]

/-- When the lower-level minimizer set is compact and nonempty and `f θ` is continuous on it, the
pessimistic hyperobjective is attained at some lower-level minimizer. -/
theorem exists_mem_lowerMinimizerSet_eq_pessimisticHyperObj {Θ X : Type*} [TopologicalSpace X]
    {f g : Θ → X → ℝ} {θ : Θ} (hc : IsCompact (lowerMinimizerSet g θ))
    (hne : (lowerMinimizerSet g θ).Nonempty)
    (hf : ContinuousOn (f θ) (lowerMinimizerSet g θ)) :
    ∃ x ∈ lowerMinimizerSet g θ, f θ x = pessimisticHyperObj f g θ := by
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn hne hf
  have hbdd : BddAbove (f θ '' lowerMinimizerSet g θ) := (hc.image_of_continuousOn hf).bddAbove
  refine ⟨x, hx, le_antisymm (le_pessimisticHyperObj hbdd hx) ?_⟩
  exact pessimisticHyperObj_le hne fun y hy ↦ hmax hy

/-- When the lower-level minimizer set is compact and nonempty and `f θ` is continuous on it, the
optimistic hyperobjective is attained at some lower-level minimizer. -/
theorem exists_mem_lowerMinimizerSet_eq_optimisticHyperObj {Θ X : Type*} [TopologicalSpace X]
    {f g : Θ → X → ℝ} {θ : Θ} (hc : IsCompact (lowerMinimizerSet g θ))
    (hne : (lowerMinimizerSet g θ).Nonempty)
    (hf : ContinuousOn (f θ) (lowerMinimizerSet g θ)) :
    ∃ x ∈ lowerMinimizerSet g θ, f θ x = optimisticHyperObj f g θ := by
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hne hf
  have hbdd : BddBelow (f θ '' lowerMinimizerSet g θ) := (hc.image_of_continuousOn hf).bddBelow
  refine ⟨x, hx, le_antisymm ?_ (optimisticHyperObj_le hbdd hx)⟩
  exact le_optimisticHyperObj hne fun y hy ↦ hmin hy

/-! ### Quantitative stability via Hausdorff distance -/

private lemma continuous_of_joint_lipschitz {Θ X : Type*} [PseudoMetricSpace Θ]
    [PseudoMetricSpace X] {f : Θ → X → ℝ} {L₁ L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hf : ∀ θ₁ θ₂ x₁ x₂, |f θ₁ x₁ - f θ₂ x₂| ≤ L₁ * dist θ₁ θ₂ + L₂ * dist x₁ x₂)
    (θ : Θ) : Continuous (f θ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hden : 0 < L₂ + 1 := by linarith
  refine ⟨ε / (L₂ + 1), div_pos hε hden, ?_⟩
  intro y hy
  rw [Real.dist_eq]
  have h1 := hf θ θ y x
  rw [dist_self, mul_zero, zero_add] at h1
  have h2 : L₂ * dist y x ≤ L₂ * (ε / (L₂ + 1)) :=
    mul_le_mul_of_nonneg_left (le_of_lt hy) hL₂
  have h3 : L₂ * (ε / (L₂ + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  exact lt_of_le_of_lt (h1.trans h2) h3

private lemma pessimisticHyperObj_sub_le_of_hausdorffDist {Θ X : Type*} [PseudoMetricSpace Θ]
    [PseudoMetricSpace X] {f g : Θ → X → ℝ} {L₁ L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hf : ∀ θ₁ θ₂ x₁ x₂, |f θ₁ x₁ - f θ₂ x₂| ≤ L₁ * dist θ₁ θ₂ + L₂ * dist x₁ x₂)
    {θ₁ θ₂ : Θ}
    (hc₁ : IsCompact (lowerMinimizerSet g θ₁))
    (hne₁ : (lowerMinimizerSet g θ₁).Nonempty)
    (hc₂ : IsCompact (lowerMinimizerSet g θ₂))
    (hne₂ : (lowerMinimizerSet g θ₂).Nonempty) :
    pessimisticHyperObj f g θ₁ - pessimisticHyperObj f g θ₂ ≤
      L₁ * dist θ₁ θ₂ +
        L₂ * Metric.hausdorffDist (lowerMinimizerSet g θ₁) (lowerMinimizerSet g θ₂) := by
  have hcont₁ : Continuous (f θ₁) := continuous_of_joint_lipschitz hL₂ hf θ₁
  have hcont₂ : Continuous (f θ₂) := continuous_of_joint_lipschitz hL₂ hf θ₂
  obtain ⟨x₁, hx₁, hEq₁⟩ :=
    exists_mem_lowerMinimizerSet_eq_pessimisticHyperObj hc₁ hne₁ hcont₁.continuousOn
  obtain ⟨x₂, hx₂, hmin₂⟩ :=
    hc₂.exists_isMinOn hne₂ (continuous_const.dist continuous_id).continuousOn
  have hdist_le : dist x₁ x₂ ≤
      Metric.hausdorffDist (lowerMinimizerSet g θ₁) (lowerMinimizerSet g θ₂) := by
    have hinfEq : Metric.infDist x₁ (lowerMinimizerSet g θ₂) = dist x₁ x₂ := by
      apply le_antisymm
      · exact Metric.infDist_le_dist_of_mem hx₂
      · exact (Metric.le_infDist hne₂).mpr fun y hy ↦ hmin₂ hy
    rw [← hinfEq]
    exact Metric.infDist_le_hausdorffDist_of_mem hx₁
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne₁ hne₂ hc₁.isBounded hc₂.isBounded)
  have hbdd₂ : BddAbove (f θ₂ '' lowerMinimizerSet g θ₂) :=
    (hc₂.image_of_continuousOn hcont₂.continuousOn).bddAbove
  have hle₂ : f θ₂ x₂ ≤ pessimisticHyperObj f g θ₂ := le_pessimisticHyperObj hbdd₂ hx₂
  have hlip : f θ₁ x₁ - f θ₂ x₂ ≤ L₁ * dist θ₁ θ₂ + L₂ * dist x₁ x₂ :=
    (le_abs_self _).trans (hf θ₁ θ₂ x₁ x₂)
  have hmul : L₂ * dist x₁ x₂ ≤
      L₂ * Metric.hausdorffDist (lowerMinimizerSet g θ₁) (lowerMinimizerSet g θ₂) :=
    mul_le_mul_of_nonneg_left hdist_le hL₂
  linarith

/-- Quantitative stability of the pessimistic hyperobjective under joint Lipschitz regularity of
the upper-level objective and Hausdorff perturbations of the lower-level minimizer set. -/
theorem abs_pessimisticHyperObj_sub_le_of_hausdorffDist {Θ X : Type*} [PseudoMetricSpace Θ]
    [PseudoMetricSpace X] {f g : Θ → X → ℝ} {L₁ L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hf : ∀ θ₁ θ₂ x₁ x₂, |f θ₁ x₁ - f θ₂ x₂| ≤ L₁ * dist θ₁ θ₂ + L₂ * dist x₁ x₂)
    {θ₁ θ₂ : Θ}
    (hc₁ : IsCompact (lowerMinimizerSet g θ₁))
    (hne₁ : (lowerMinimizerSet g θ₁).Nonempty)
    (hc₂ : IsCompact (lowerMinimizerSet g θ₂))
    (hne₂ : (lowerMinimizerSet g θ₂).Nonempty) :
    |pessimisticHyperObj f g θ₁ - pessimisticHyperObj f g θ₂| ≤
      L₁ * dist θ₁ θ₂ +
        L₂ * Metric.hausdorffDist (lowerMinimizerSet g θ₁) (lowerMinimizerSet g θ₂) := by
  rw [abs_sub_le_iff]
  refine ⟨pessimisticHyperObj_sub_le_of_hausdorffDist hL₂ hf hc₁ hne₁ hc₂ hne₂, ?_⟩
  have hrev := pessimisticHyperObj_sub_le_of_hausdorffDist hL₂ hf hc₂ hne₂ hc₁ hne₁
  rwa [dist_comm, Metric.hausdorffDist_comm] at hrev

/-- Quantitative stability of the optimistic hyperobjective under joint Lipschitz regularity of
the upper-level objective and Hausdorff perturbations of the lower-level minimizer set. -/
theorem abs_optimisticHyperObj_sub_le_of_hausdorffDist {Θ X : Type*} [PseudoMetricSpace Θ]
    [PseudoMetricSpace X] {f g : Θ → X → ℝ} {L₁ L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hf : ∀ θ₁ θ₂ x₁ x₂, |f θ₁ x₁ - f θ₂ x₂| ≤ L₁ * dist θ₁ θ₂ + L₂ * dist x₁ x₂)
    {θ₁ θ₂ : Θ}
    (hc₁ : IsCompact (lowerMinimizerSet g θ₁))
    (hne₁ : (lowerMinimizerSet g θ₁).Nonempty)
    (hc₂ : IsCompact (lowerMinimizerSet g θ₂))
    (hne₂ : (lowerMinimizerSet g θ₂).Nonempty) :
    |optimisticHyperObj f g θ₁ - optimisticHyperObj f g θ₂| ≤
      L₁ * dist θ₁ θ₂ +
        L₂ * Metric.hausdorffDist (lowerMinimizerSet g θ₁) (lowerMinimizerSet g θ₂) := by
  rw [optimisticHyperObj_eq_neg_pessimisticHyperObj,
    optimisticHyperObj_eq_neg_pessimisticHyperObj, neg_sub_neg, abs_sub_comm]
  have hf_neg : ∀ θ₁ θ₂ x₁ x₂,
      |(-f θ₁ x₁) - (-f θ₂ x₂)| ≤ L₁ * dist θ₁ θ₂ + L₂ * dist x₁ x₂ := by
    intro θ₁ θ₂ x₁ x₂
    rw [neg_sub_neg, abs_sub_comm]
    exact hf θ₁ θ₂ x₁ x₂
  exact abs_pessimisticHyperObj_sub_le_of_hausdorffDist hL₂ hf_neg hc₁ hne₁ hc₂ hne₂

/-- Lipschitz transfer from Hausdorff-Lipschitz lower-level solution sets to the pessimistic
hyperobjective. -/
theorem abs_pessimisticHyperObj_sub_le_of_lipschitz_hausdorff {Θ X : Type*} [PseudoMetricSpace Θ]
    [PseudoMetricSpace X] {f g : Θ → X → ℝ} {L₁ L₂ L_S : ℝ} (hL₂ : 0 ≤ L₂)
    (hf : ∀ θ₁ θ₂ x₁ x₂, |f θ₁ x₁ - f θ₂ x₂| ≤ L₁ * dist θ₁ θ₂ + L₂ * dist x₁ x₂)
    {θ₁ θ₂ : Θ}
    (hc₁ : IsCompact (lowerMinimizerSet g θ₁))
    (hne₁ : (lowerMinimizerSet g θ₁).Nonempty)
    (hc₂ : IsCompact (lowerMinimizerSet g θ₂))
    (hne₂ : (lowerMinimizerSet g θ₂).Nonempty)
    (hS : Metric.hausdorffDist (lowerMinimizerSet g θ₁) (lowerMinimizerSet g θ₂) ≤
      L_S * dist θ₁ θ₂) :
    |pessimisticHyperObj f g θ₁ - pessimisticHyperObj f g θ₂| ≤
      (L₁ + L₂ * L_S) * dist θ₁ θ₂ := by
  have h1 := abs_pessimisticHyperObj_sub_le_of_hausdorffDist hL₂ hf hc₁ hne₁ hc₂ hne₂
  have h2 := mul_le_mul_of_nonneg_left hS hL₂
  linarith

/-! ### Non-degenerate witness with multi-valued lower-level minimizers -/

/-- Non-degenerate example where the lower-level minimizer set is `{-1, 1}` (non-singleton and
compact) and the optimistic hyperobjective is strictly smaller than the pessimistic
hyperobjective. -/
theorem exists_nonSingleton_pessimisticHyperObj_strict_lt :
    ∃ (f g : ℝ → ℝ → ℝ) (θ : ℝ),
      (lowerMinimizerSet g θ).Nontrivial ∧
      IsCompact (lowerMinimizerSet g θ) ∧
      optimisticHyperObj f g θ < pessimisticHyperObj f g θ := by
  let f : ℝ → ℝ → ℝ := fun _ x ↦ x
  let g : ℝ → ℝ → ℝ := fun _ x ↦ (x ^ 2 - 1) ^ 2
  have hS : lowerMinimizerSet g 0 = ({-1, 1} : Set ℝ) := by
    ext x
    rw [mem_lowerMinimizerSet_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hle := hx 1
      dsimp only [g] at hle
      have hsq : (x ^ 2 - 1) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      have hsub : x ^ 2 - 1 = 0 := sq_eq_zero_iff.mp hsq
      have hfac : (x - 1) * (x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · right; linarith
      · left; linarith
    · rintro (rfl | rfl) y
      · dsimp only [g]
        have : ((-1 : ℝ) ^ 2 - 1) ^ 2 = 0 := by norm_num
        rw [this]
        exact sq_nonneg _
      · dsimp only [g]
        have : ((1 : ℝ) ^ 2 - 1) ^ 2 = 0 := by norm_num
        rw [this]
        exact sq_nonneg _
  have hnt : (lowerMinimizerSet g 0).Nontrivial := by
    rw [hS]
    exact ⟨-1, by simp, 1, by simp, by norm_num⟩
  have hc : IsCompact (lowerMinimizerSet g 0) := by
    rw [hS]
    exact (isCompact_singleton (x := (-1 : ℝ))).union isCompact_singleton
  have hopt : optimisticHyperObj f g 0 = -1 := by
    apply le_antisymm
    · have hbdd : BddBelow (f 0 '' lowerMinimizerSet g 0) :=
        (hc.image_of_continuousOn continuous_id.continuousOn).bddBelow
      exact optimisticHyperObj_le hbdd (by rw [hS]; simp)
    · refine le_optimisticHyperObj ⟨1, by rw [hS]; simp⟩ ?_
      intro x hx
      rw [hS] at hx
      rcases hx with rfl | rfl <;> norm_num [f]
  have hpess : pessimisticHyperObj f g 0 = 1 := by
    apply le_antisymm
    · refine pessimisticHyperObj_le ⟨1, by rw [hS]; simp⟩ ?_
      intro x hx
      rw [hS] at hx
      rcases hx with rfl | rfl <;> norm_num [f]
    · have hbdd : BddAbove (f 0 '' lowerMinimizerSet g 0) :=
        (hc.image_of_continuousOn continuous_id.continuousOn).bddAbove
      exact le_pessimisticHyperObj hbdd (by rw [hS]; simp)
  exact ⟨f, g, 0, hnt, hc, by linarith⟩

end

end Optimization.Bilevel
