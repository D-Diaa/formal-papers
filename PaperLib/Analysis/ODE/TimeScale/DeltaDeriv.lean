module

public import PaperLib.Analysis.ODE.TimeScale.Core
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hilger Vector-Valued `Δ`-Derivative and Algebraic Calculus on Time Scales

Foundational development of Stefan Hilger's `Δ`-derivative for normed-space-valued functions
`f : ℝ → E` on arbitrary `_root_.TimeScale`s under standard Lean axioms, extending
`PaperLib.Analysis.TimeScales.Basic` and `PaperLib.Analysis.ODE.TimeScale.Core`:

1. **Vector-valued `Δ`-derivative relation and operator**:
   `HasVectorDeltaDerivAt`, `HasVectorDeltaDerivAt.unique`, `VectorDeltaDifferentiableAt`,
   `vectorDeltaDeriv`, `vectorDeltaDeriv2`, and agreement with scalar `HasDeltaDerivAt` and
   `deltaDeriv` (`hasVectorDeltaDerivAt_real_iff`, `vectorDeltaDeriv_real_eq`).
2. **Basic properties and exact characterizations**:
   shift identity `HasVectorDeltaDerivAt.sigma_eq` (`f(σ(t)) = f(t) + μ(t) • f^Δ(t)`), continuity
   within `𝕋` at `Δ`-differentiable points (`HasVectorDeltaDerivAt.continuousWithinAt`),
   right-scattered characterization (`hasVectorDeltaDerivAt_iff_of_isRightScattered`), isolated
   points (`hasVectorDeltaDerivAt_of_isolated`), and non-right-scattered equivalence with Euclidean
   `HasDerivWithinAt` (`hasVectorDeltaDerivAt_iff_hasDerivWithinAt`).
3. **Linearity and algebra calculus rules**:
   constants (`hasVectorDeltaDerivAt_const`), identity (`hasVectorDeltaDerivAt_id`), addition,
   negation, subtraction, real and `RCLike` scalar multiplication (`const_smul`,
   `const_smul_rclike`), congruence (`HasVectorDeltaDerivAt.congr_on`), both asymmetric product
   rules over `NormedCommRing` algebras (`HasVectorDeltaDerivAt.mul`,
   `HasVectorDeltaDerivAt.mul'`, `vectorDeltaDeriv_mul`, `vectorDeltaDeriv_mul'`), and Wronskian
   `Δ`-derivative identities (`hasVectorDeltaDerivAt_wronskian`,
   `hasVectorDeltaDerivAt_wronskian'`).

## Main declarations

* `TimeScale.HasVectorDeltaDerivAt`, `TimeScale.HasVectorDeltaDerivAt.unique`,
  `TimeScale.VectorDeltaDifferentiableAt`, `TimeScale.vectorDeltaDeriv`,
  `TimeScale.vectorDeltaDeriv2`, `TimeScale.hasVectorDeltaDerivAt_real_iff`,
  `TimeScale.vectorDeltaDeriv_real_eq`.
* `TimeScale.HasVectorDeltaDerivAt.sigma_eq`,
  `TimeScale.HasVectorDeltaDerivAt.continuousWithinAt`,
  `TimeScale.hasVectorDeltaDerivAt_iff_of_isRightScattered`,
  `TimeScale.hasVectorDeltaDerivAt_of_isolated`,
  `TimeScale.hasVectorDeltaDerivAt_iff_hasDerivWithinAt`.
* `TimeScale.hasVectorDeltaDerivAt_const`, `TimeScale.hasVectorDeltaDerivAt_id`,
  `TimeScale.HasVectorDeltaDerivAt.add`, `TimeScale.HasVectorDeltaDerivAt.sub`,
  `TimeScale.HasVectorDeltaDerivAt.neg`, `TimeScale.HasVectorDeltaDerivAt.const_smul`,
  `TimeScale.HasVectorDeltaDerivAt.const_smul_rclike`, `TimeScale.HasVectorDeltaDerivAt.congr_on`,
  `TimeScale.HasVectorDeltaDerivAt.mul`, `TimeScale.HasVectorDeltaDerivAt.mul'`,
  `TimeScale.hasVectorDeltaDerivAt_wronskian`, `TimeScale.hasVectorDeltaDerivAt_wronskian'`.
-/

public section

namespace TimeScale

section DeltaDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Hilger's **`Δ`-derivative relation**: `f : ℝ → E` has `Δ`-derivative `f'` at `t` on `𝕋` if
`t ∈ 𝕋.kappaTop` and `‖f (σ(t)) - f(s) - (σ(t) - s) • f'‖ ≤ ε * |σ(t) - s|` near `t` in `𝕋`. -/
def HasVectorDeltaDerivAt (𝕋 : TimeScale) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  t ∈ 𝕋.kappaTop ∧
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ →
      ‖f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f'‖ ≤ ε * |𝕋.sigma t - s|

/-- Definitional unfolding of `HasVectorDeltaDerivAt`. -/
theorem hasVectorDeltaDerivAt_def (𝕋 : TimeScale) (f : ℝ → E) (f' : E) (t : ℝ) :
    𝕋.HasVectorDeltaDerivAt f f' t =
      (t ∈ 𝕋.kappaTop ∧
        ∀ ε > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ →
          ‖f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f'‖ ≤ ε * |𝕋.sigma t - s|) := by rfl

/-- Membership in `𝕋.kappaTop` extracted from `HasVectorDeltaDerivAt`. -/
theorem HasVectorDeltaDerivAt.mem_kappaTop {𝕋 : TimeScale} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : 𝕋.HasVectorDeltaDerivAt f f' t) : t ∈ 𝕋.kappaTop := h.1

/-- Membership in `𝕋` extracted from `HasVectorDeltaDerivAt`. -/
theorem HasVectorDeltaDerivAt.mem {𝕋 : TimeScale} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : 𝕋.HasVectorDeltaDerivAt f f' t) : t ∈ 𝕋 := 𝕋.kappaTop_subset_carrier h.1

/-- Uniqueness of the Hilger `Δ`-derivative at every point `t` (requiring `t ∈ 𝕋.kappaTop`). -/
theorem HasVectorDeltaDerivAt.unique {𝕋 : TimeScale} {f : ℝ → E} {f'₁ f'₂ : E} {t : ℝ}
    (h₁ : 𝕋.HasVectorDeltaDerivAt f f'₁ t) (h₂ : 𝕋.HasVectorDeltaDerivAt f f'₂ t) :
    f'₁ = f'₂ := by
  by_contra hne
  have hpos : 0 < ‖f'₁ - f'₂‖ := norm_sub_pos_iff.mpr hne
  let ε : ℝ := ‖f'₁ - f'₂‖ / 4
  have hε : 0 < ε := by positivity
  obtain ⟨δ₁, hδ₁, H₁⟩ := h₁.2 ε hε
  obtain ⟨δ₂, hδ₂, H₂⟩ := h₂.2 ε hε
  have hex : ∃ s ∈ 𝕋, |s - t| < min δ₁ δ₂ ∧ 𝕋.sigma t ≠ s := by
    rcases (𝕋.le_sigma t).eq_or_lt with hfw | hrs
    · obtain ⟨s, hsT, hst, hlt⟩ :=
        exists_mem_ne_abs_sub_lt_of_mem_kappaTop h₁.1 hfw.symm (lt_min hδ₁ hδ₂)
      exact ⟨s, hsT, hlt, by rw [← hfw]; exact hst.symm⟩
    · exact ⟨t, h₁.mem, by simp [lt_min hδ₁ hδ₂], hrs.ne'⟩
  rcases hex with ⟨s, hsT, hlt, hneq⟩
  have hb₁ := H₁ s hsT (hlt.trans_le (min_le_left _ _))
  have hb₂ := H₂ s hsT (hlt.trans_le (min_le_right _ _))
  have hdiff :
      (𝕋.sigma t - s) • (f'₁ - f'₂) =
        (f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f'₂) -
          (f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f'₁) := by
    rw [smul_sub]; abel
  have hnorm : |𝕋.sigma t - s| * ‖f'₁ - f'₂‖ ≤ 2 * ε * |𝕋.sigma t - s| := by
    calc
      |𝕋.sigma t - s| * ‖f'₁ - f'₂‖
          = ‖(𝕋.sigma t - s) • (f'₁ - f'₂)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖(f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f'₂) -
            (f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f'₁)‖ := by rw [hdiff]
      _ ≤ ‖f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f'₂‖ +
            ‖f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f'₁‖ := norm_sub_le _ _
      _ ≤ 2 * ε * |𝕋.sigma t - s| := by linarith
  have habs : 0 < |𝕋.sigma t - s| := abs_sub_pos.mpr hneq
  have hle : ‖f'₁ - f'₂‖ ≤ 2 * ε := by nlinarith
  linarith [show 2 * ε = ‖f'₁ - f'₂‖ / 2 by dsimp [ε]; ring]

/-- A function `f : ℝ → E` is `Δ`-differentiable at `t` on `𝕋` if it admits a
`Δ`-derivative. -/
def VectorDeltaDifferentiableAt (𝕋 : TimeScale) (f : ℝ → E) (t : ℝ) : Prop :=
  ∃ f', 𝕋.HasVectorDeltaDerivAt f f' t

/-- Definitional unfolding of `VectorDeltaDifferentiableAt`. -/
theorem vectorDeltaDifferentiableAt_def (𝕋 : TimeScale) (f : ℝ → E) (t : ℝ) :
    𝕋.VectorDeltaDifferentiableAt f t = (∃ f', 𝕋.HasVectorDeltaDerivAt f f' t) := by rfl

/-- Extract `VectorDeltaDifferentiableAt` from `HasVectorDeltaDerivAt`. -/
theorem HasVectorDeltaDerivAt.vectorDeltaDifferentiableAt {𝕋 : TimeScale} {f : ℝ → E}
    {f' : E} {t : ℝ} (h : 𝕋.HasVectorDeltaDerivAt f f' t) :
    𝕋.VectorDeltaDifferentiableAt f t :=
  ⟨f', h⟩

/-- Hilger's **`Δ`-derivative** `f^Δ(t)`, defaulting to `0` when `f` is not
`Δ`-differentiable at `t`. -/
noncomputable def vectorDeltaDeriv (𝕋 : TimeScale) (f : ℝ → E) (t : ℝ) : E := by
  classical
  exact if h : ∃ f', 𝕋.HasVectorDeltaDerivAt f f' t then Classical.choose h else 0

/-- Definitional unfolding of `vectorDeltaDeriv`. -/
theorem vectorDeltaDeriv_def (𝕋 : TimeScale) (f : ℝ → E) (t : ℝ) :
    𝕋.vectorDeltaDeriv f t =
      by classical exact
        if h : ∃ f', 𝕋.HasVectorDeltaDerivAt f f' t then Classical.choose h else 0 := by rfl

/-- Evaluation of `vectorDeltaDeriv` from a `HasVectorDeltaDerivAt` witness. -/
theorem HasVectorDeltaDerivAt.vectorDeltaDeriv_eq {𝕋 : TimeScale} {f : ℝ → E} {f' : E}
    {t : ℝ} (h : 𝕋.HasVectorDeltaDerivAt f f' t) : 𝕋.vectorDeltaDeriv f t = f' := by
  classical
  have hex : ∃ g', 𝕋.HasVectorDeltaDerivAt f g' t := ⟨f', h⟩
  rw [vectorDeltaDeriv_def]; split_ifs
  exact (Classical.choose_spec hex).unique h

/-- If `f` is `Δ`-differentiable at `t`, it has `Δ`-derivative `𝕋.vectorDeltaDeriv f t`. -/
theorem VectorDeltaDifferentiableAt.hasVectorDeltaDerivAt {𝕋 : TimeScale} {f : ℝ → E}
    {t : ℝ} (h : 𝕋.VectorDeltaDifferentiableAt f t) :
    𝕋.HasVectorDeltaDerivAt f (𝕋.vectorDeltaDeriv f t) t := by
  classical
  have hex : ∃ f', 𝕋.HasVectorDeltaDerivAt f f' t := h
  rw [vectorDeltaDeriv_def]; split_ifs
  exact Classical.choose_spec hex

/-- Outside `𝕋.kappaTop`, `vectorDeltaDeriv` takes the junk value `0`. -/
theorem vectorDeltaDeriv_eq_zero_of_not_mem_kappaTop {𝕋 : TimeScale} {f : ℝ → E} {t : ℝ}
    (ht : t ∉ 𝕋.kappaTop) : 𝕋.vectorDeltaDeriv f t = 0 := by
  classical
  have hnot : ¬ ∃ f', 𝕋.HasVectorDeltaDerivAt f f' t := fun ⟨_, hf'⟩ ↦ ht hf'.1
  rw [vectorDeltaDeriv_def]; split_ifs; rfl

/-- Second `Δ`-derivative `f^{ΔΔ}(t)`, defined on `𝕋.kappa` when `𝕋.kappaTop` is nonempty. -/
noncomputable def vectorDeltaDeriv2 (𝕋 : TimeScale) (f : ℝ → E) (t : ℝ) : E := by
  classical
  exact if h : 𝕋.kappaTop.Nonempty then (𝕋.kappa h).vectorDeltaDeriv (𝕋.vectorDeltaDeriv f) t
    else 0

/-- Definitional unfolding of `vectorDeltaDeriv2`. -/
theorem vectorDeltaDeriv2_def (𝕋 : TimeScale) (f : ℝ → E) (t : ℝ) :
    𝕋.vectorDeltaDeriv2 f t =
      by classical exact
        if h : 𝕋.kappaTop.Nonempty then (𝕋.kappa h).vectorDeltaDeriv (𝕋.vectorDeltaDeriv f) t
        else 0 := by rfl

/-- Unfolding `vectorDeltaDeriv2` when `𝕋.kappaTop` is nonempty. -/
@[simp]
theorem vectorDeltaDeriv2_eq_kappa_vectorDeltaDeriv {𝕋 : TimeScale}
    (hne : 𝕋.kappaTop.Nonempty) (f : ℝ → E) (t : ℝ) :
    𝕋.vectorDeltaDeriv2 f t = (𝕋.kappa hne).vectorDeltaDeriv (𝕋.vectorDeltaDeriv f) t := by
  classical rw [vectorDeltaDeriv2_def]; split_ifs; rfl

/-- Outside `𝕋.kappaTop2`, `vectorDeltaDeriv2` takes the value `0`. -/
theorem vectorDeltaDeriv2_eq_zero_of_not_mem_kappaTop2 {𝕋 : TimeScale} {f : ℝ → E} {t : ℝ}
    (ht : t ∉ 𝕋.kappaTop2) : 𝕋.vectorDeltaDeriv2 f t = 0 := by
  classical rw [vectorDeltaDeriv2_def]; split_ifs with h
  · apply vectorDeltaDeriv_eq_zero_of_not_mem_kappaTop
    rwa [kappaTop2_eq_kappa_kappaTop h] at ht
  · rfl

/-- Equivalence between `HasVectorDeltaDerivAt` and scalar `TimeScale.HasDeltaDerivAt` when
`E = ℝ`. -/
theorem hasVectorDeltaDerivAt_real_iff {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ} :
    𝕋.HasVectorDeltaDerivAt f f' t ↔ 𝕋.HasDeltaDerivAt f f' t := by
  rw [hasVectorDeltaDerivAt_def, hasDeltaDerivAt_def]
  simp only [Real.norm_eq_abs, smul_eq_mul, mul_comm]

/-- Equality between `vectorDeltaDeriv` and scalar `TimeScale.deltaDeriv` when `E = ℝ`. -/
theorem vectorDeltaDeriv_real_eq {𝕋 : TimeScale} {f : ℝ → ℝ} {t : ℝ} :
    𝕋.vectorDeltaDeriv f t = 𝕋.deltaDeriv f t := by
  by_cases h : 𝕋.VectorDeltaDifferentiableAt f t
  · have hd := h.hasVectorDeltaDerivAt
    exact (hasVectorDeltaDerivAt_real_iff.mp hd).deltaDeriv.symm
  · have hnot : ¬ ∃ f', 𝕋.HasDeltaDerivAt f f' t :=
      fun ⟨f', hf'⟩ ↦ h ⟨f', hasVectorDeltaDerivAt_real_iff.mpr hf'⟩
    have hnotv : ¬ ∃ f', 𝕋.HasVectorDeltaDerivAt f f' t := h
    rw [deltaDeriv_eq_zero_of_not_exists hnot]
    classical rw [vectorDeltaDeriv_def]; split_ifs; rfl

/-- Shift identity `f(σ(t)) = f(t) + μ(t) • f'` for any `Δ`-differentiable function at `t`. -/
theorem HasVectorDeltaDerivAt.sigma_eq {𝕋 : TimeScale} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : 𝕋.HasVectorDeltaDerivAt f f' t) : f (𝕋.sigma t) = f t + 𝕋.mu t • f' := by
  have h0 : ‖f (𝕋.sigma t) - f t - 𝕋.mu t • f'‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra! hpos
    have hden : 0 < 𝕋.mu t + 1 := by linarith [𝕋.mu_nonneg t]
    obtain ⟨δ, hδ, H⟩ := h.2 _ (div_pos hpos hden)
    have hb := H t h.mem (by simp [hδ])
    rw [← mu_def, abs_of_nonneg (𝕋.mu_nonneg t)] at hb
    have hlt :
        ‖f (𝕋.sigma t) - f t - 𝕋.mu t • f'‖ / (𝕋.mu t + 1) * 𝕋.mu t <
          ‖f (𝕋.sigma t) - f t - 𝕋.mu t • f'‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [𝕋.mu_nonneg t]
    linarith
  have heq : f (𝕋.sigma t) - f t = 𝕋.mu t • f' := sub_eq_zero.mp (norm_eq_zero.mp h0)
  rw [← heq, add_sub_cancel]

/-- Shift identity `f(σ(t)) = f(t) + μ(t) • f^Δ(t)` in terms of `vectorDeltaDeriv`. -/
theorem VectorDeltaDifferentiableAt.sigma_eq {𝕋 : TimeScale} {f : ℝ → E} {t : ℝ}
    (h : 𝕋.VectorDeltaDifferentiableAt f t) :
    f (𝕋.sigma t) = f t + 𝕋.mu t • 𝕋.vectorDeltaDeriv f t :=
  h.hasVectorDeltaDerivAt.sigma_eq

/-- Every `Δ`-differentiable function at `t` is continuous within `𝕋` at `t`
(Bohner--Peterson). -/
theorem HasVectorDeltaDerivAt.continuousWithinAt {𝕋 : TimeScale} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : 𝕋.HasVectorDeltaDerivAt f f' t) : ContinuousWithinAt f (𝕋 : Set ℝ) t := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let D : ℝ := 𝕋.mu t + 1
  have hD : 0 < D := by dsimp [D]; linarith [𝕋.mu_nonneg t]
  let ε' : ℝ := ε / (2 * D)
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ₀, hδ₀, H⟩ := h.2 ε' hε'
  let M : ℝ := ‖f'‖ + ε' + 1
  have hM : 0 < M := by positivity
  refine ⟨min δ₀ (ε / (2 * M)), lt_min hδ₀ (div_pos hε (by positivity)), fun s hsT hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist; rw [dist_eq_norm]
  have hb := H s hsT (hdist.trans_le (min_le_left _ _))
  have hsM : |s - t| < ε / (2 * M) := hdist.trans_le (min_le_right _ _)
  have hvec :
      f s - f t = (s - t) • f' - (f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f') := by
    have hsmul : 𝕋.mu t • f' - (𝕋.sigma t - s) • f' = (s - t) • f' := by
      rw [← sub_smul, mu_def]; congr 1; ring
    rw [h.sigma_eq, ← hsmul]; abel
  have habs_jump : |𝕋.sigma t - s| ≤ 𝕋.mu t + |s - t| := by
    have htri := abs_sub_le (𝕋.sigma t) t s
    rwa [← mu_def, abs_of_nonneg (𝕋.mu_nonneg t), abs_sub_comm t s] at htri
  have hnorm : ‖f s - f t‖ ≤ |s - t| * (‖f'‖ + ε') + ε' * 𝕋.mu t := by
    calc
      ‖f s - f t‖
          = ‖(s - t) • f' - (f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f')‖ := by rw [hvec]
      _ ≤ ‖(s - t) • f'‖ + ‖f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f'‖ := norm_sub_le _ _
      _ ≤ |s - t| * ‖f'‖ + ε' * |𝕋.sigma t - s| := by
            rw [norm_smul, Real.norm_eq_abs]; exact add_le_add le_rfl hb
      _ ≤ |s - t| * ‖f'‖ + ε' * (𝕋.mu t + |s - t|) := by gcongr
      _ = |s - t| * (‖f'‖ + ε') + ε' * 𝕋.mu t := by ring
  have h1 : |s - t| * (‖f'‖ + ε') < ε / 2 := by
    have hltM : |s - t| * M < ε / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * M)).mp hsM; linarith
    have hleM : |s - t| * (‖f'‖ + ε') ≤ |s - t| * M := by
      dsimp [M]; nlinarith [abs_nonneg (s - t)]
    exact hleM.trans_lt hltM
  have h2 : ε' * 𝕋.mu t < ε / 2 := by
    have hleD : 𝕋.mu t < D := by dsimp [D]; linarith
    calc ε' * 𝕋.mu t < ε' * D := mul_lt_mul_of_pos_left hleD hε'
      _ = ε / 2 := by dsimp [ε']; field_simp [hD.ne']
  linarith

/-- Characterization of `HasVectorDeltaDerivAt` at a right-scattered point `t`:
`f` has `Δ`-derivative `f'` at `t` iff `f` is continuous within `𝕋` at `t` and
`f' = μ(t)⁻¹ • (f(σ(t)) - f(t))`. -/
theorem hasVectorDeltaDerivAt_iff_of_isRightScattered {𝕋 : TimeScale} {f : ℝ → E} {f' : E}
    {t : ℝ} (hrs : 𝕋.IsRightScattered t) :
    𝕋.HasVectorDeltaDerivAt f f' t ↔
      ContinuousWithinAt f (𝕋 : Set ℝ) t ∧ f' = (𝕋.mu t)⁻¹ • (f (𝕋.sigma t) - f t) := by
  have hμ : 0 < 𝕋.mu t := hrs.mu_pos
  constructor
  · intro h
    refine ⟨h.continuousWithinAt, ?_⟩
    have hsub : f (𝕋.sigma t) - f t = 𝕋.mu t • f' := by rw [h.sigma_eq, add_sub_cancel_left]
    rw [hsub, inv_smul_smul₀ hμ.ne']
  · rintro ⟨hcont, rfl⟩
    refine ⟨hrs.mem_kappaTop, fun ε hε ↦ ?_⟩
    let q : E := (𝕋.mu t)⁻¹ • (f (𝕋.sigma t) - f t)
    have hμq : 𝕋.mu t • q = f (𝕋.sigma t) - f t := smul_inv_smul₀ hμ.ne' _
    let C : ℝ := ε * (𝕋.mu t / 2)
    have hC : 0 < C := by positivity
    let η : ℝ := min (𝕋.mu t / 2) (C / (2 * (‖q‖ + 1)))
    have hη : 0 < η := lt_min (half_pos hμ) (div_pos hC (by positivity))
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ₁, hδ₁, Hc⟩ := hcont (C / 2) (half_pos hC)
    refine ⟨min δ₁ η, lt_min hδ₁ hη, fun s hsT hdist ↦ ?_⟩
    have hsδ₁ : dist s t < δ₁ := by rw [Real.dist_eq]; exact hdist.trans_le (min_le_left _ _)
    have hsη : |s - t| < η := hdist.trans_le (min_le_right _ _)
    have hfc : ‖f s - f t‖ < C / 2 := by simpa [dist_eq_norm] using Hc hsT hsδ₁
    have hjump_ge : 𝕋.mu t / 2 ≤ |𝕋.sigma t - s| := by
      have := (abs_lt.mp (hsη.trans_le (min_le_left _ _))).2
      have := 𝕋.mu_def t
      exact (by linarith : 𝕋.mu t / 2 ≤ 𝕋.sigma t - s).trans (le_abs_self _)
    have hrew :
        f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • q = -(f s - f t) + (s - t) • q := by
      have hsmul : (𝕋.sigma t - s) • q = 𝕋.mu t • q - (s - t) • q := by
        rw [← sub_smul, mu_def]; congr 1; ring
      rw [hsmul, hμq]; abel
    have hq_lt : |s - t| * ‖q‖ < C / 2 := by
      have hs_q := hsη.trans_le (min_le_right _ _)
      have h1 : |s - t| * (‖q‖ + 1) < C / 2 := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * (‖q‖ + 1))).mp hs_q; linarith
      nlinarith [abs_nonneg (s - t)]
    calc
      ‖f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • q‖
          = ‖-(f s - f t) + (s - t) • q‖ := by rw [hrew]
      _ ≤ ‖-(f s - f t)‖ + ‖(s - t) • q‖ := norm_add_le _ _
      _ = ‖f s - f t‖ + |s - t| * ‖q‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ C := by linarith
      _ = ε * (𝕋.mu t / 2) := rfl
      _ ≤ ε * |𝕋.sigma t - s| := mul_le_mul_of_nonneg_left hjump_ge hε.le

/-- At an isolated right-scattered point `t`, every function has `Δ`-derivative
`μ(t)⁻¹ • (f(σ(t)) - f(t))`. -/
theorem hasVectorDeltaDerivAt_of_isolated {𝕋 : TimeScale} {t : ℝ} (hrs : 𝕋.IsRightScattered t)
    (hiso : ∃ r > 0, ∀ s ∈ 𝕋, |s - t| < r → s = t) (f : ℝ → E) :
    𝕋.HasVectorDeltaDerivAt f ((𝕋.mu t)⁻¹ • (f (𝕋.sigma t) - f t)) t := by
  rw [hasVectorDeltaDerivAt_iff_of_isRightScattered hrs]
  refine ⟨?_, rfl⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases hiso with ⟨r, hr, Hiso⟩
  refine ⟨r, hr, fun s hsT hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  rw [Hiso s hsT hdist, dist_self]
  exact hε

/-- At a point `t` that is both left-scattered and right-scattered, every function has
`Δ`-derivative `μ(t)⁻¹ • (f(σ(t)) - f(t))`. -/
theorem hasVectorDeltaDerivAt_of_isLeftScattered_of_isRightScattered {𝕋 : TimeScale} {t : ℝ}
    (hls : 𝕋.IsLeftScattered t) (hrs : 𝕋.IsRightScattered t) (f : ℝ → E) :
    𝕋.HasVectorDeltaDerivAt f ((𝕋.mu t)⁻¹ • (f (𝕋.sigma t) - f t)) t := by
  apply hasVectorDeltaDerivAt_of_isolated hrs
  refine ⟨min (t - 𝕋.rho t) (𝕋.sigma t - t),
    lt_min (sub_pos.mpr hls.2) (sub_pos.mpr hrs.2), fun s hsT hdist ↦ ?_⟩
  have h1 := (abs_lt.mp (hdist.trans_le (min_le_left _ _))).1
  have h2 := (abs_lt.mp (hdist.trans_le (min_le_right _ _))).2
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact (𝕋.notMem_of_rho_lt_lt (by linarith) hst hsT).elim
  · rfl
  · exact (𝕋.notMem_of_lt_lt_sigma hts (by linarith) hsT).elim

/-- Characterization of `HasVectorDeltaDerivAt` at a non-right-scattered point `t ∈ 𝕋.kappaTop`:
`𝕋.HasVectorDeltaDerivAt f f' t ↔ HasDerivWithinAt f f' (𝕋 : Set ℝ) t`. -/
theorem hasVectorDeltaDerivAt_iff_hasDerivWithinAt {𝕋 : TimeScale} {f : ℝ → E} {f' : E}
    {t : ℝ} (ht : t ∈ 𝕋.kappaTop) (hd : 𝕋.sigma t = t) :
    𝕋.HasVectorDeltaDerivAt f f' t ↔ HasDerivWithinAt f f' (𝕋 : Set ℝ) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := h.2 ε hε
    refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun s ⟨hsball, hsT⟩ ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hsball
    have hb := H s hsT hsball
    rw [hd] at hb
    have hnorm : ‖f s - f t - (s - t) • f'‖ = ‖f t - f s - (t - s) • f'‖ := by
      rw [← norm_neg]; congr 1; rw [sub_smul, sub_smul]; abel
    change ‖f s - f t - (s - t) • f'‖ ≤ ε * ‖s - t‖
    rwa [hnorm, Real.norm_eq_abs, abs_sub_comm]
  · intro h
    refine ⟨ht, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, H⟩ := Metric.mem_nhdsWithin_iff.mp (h hε)
    refine ⟨δ, hδ, fun s hsT hdist ↦ ?_⟩
    have hb : ‖f s - f t - (s - t) • f'‖ ≤ ε * ‖s - t‖ :=
      H ⟨by rwa [Metric.mem_ball, Real.dist_eq], hsT⟩
    rw [hd]
    have hnorm : ‖f t - f s - (t - s) • f'‖ = ‖f s - f t - (s - t) • f'‖ := by
      rw [← norm_neg]; congr 1; rw [sub_smul, sub_smul]; abel
    rw [hnorm]
    rwa [Real.norm_eq_abs, abs_sub_comm] at hb

/-- A constant function has `Δ`-derivative `0` at every `t ∈ 𝕋.kappaTop`. -/
theorem hasVectorDeltaDerivAt_const {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋.kappaTop) (c : E) :
    𝕋.HasVectorDeltaDerivAt (fun _ ↦ c) 0 t := by
  refine ⟨ht, fun ε hε ↦ ⟨1, one_pos, fun s _ _ ↦ ?_⟩⟩
  simp only [sub_self, smul_zero, norm_zero]; positivity

/-- `@[simp]` evaluation of `vectorDeltaDeriv` on a constant function. -/
@[simp]
theorem vectorDeltaDeriv_const (𝕋 : TimeScale) (c : E) (t : ℝ) :
    𝕋.vectorDeltaDeriv (fun _ ↦ c) t = 0 := by
  by_cases ht : t ∈ 𝕋.kappaTop
  · exact (hasVectorDeltaDerivAt_const ht c).vectorDeltaDeriv_eq
  · exact vectorDeltaDeriv_eq_zero_of_not_mem_kappaTop ht

/-- The identity function `fun s : ℝ ↦ s` has `Δ`-derivative `1` at every `t ∈ 𝕋.kappaTop`. -/
theorem hasVectorDeltaDerivAt_id {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋.kappaTop) :
    𝕋.HasVectorDeltaDerivAt (fun s : ℝ ↦ s) 1 t := by
  refine ⟨ht, fun ε hε ↦ ⟨1, one_pos, fun s _ _ ↦ ?_⟩⟩
  simp only [smul_eq_mul, mul_one, sub_self, norm_zero]; positivity

/-- `@[simp]` evaluation of `vectorDeltaDeriv` on `id` at `t ∈ 𝕋.kappaTop`. -/
@[simp]
theorem vectorDeltaDeriv_id {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋.kappaTop) :
    𝕋.vectorDeltaDeriv (fun s : ℝ ↦ s) t = 1 :=
  (hasVectorDeltaDerivAt_id ht).vectorDeltaDeriv_eq

/-- Sum rule for `HasVectorDeltaDerivAt`. -/
theorem HasVectorDeltaDerivAt.add {𝕋 : TimeScale} {f g : ℝ → E} {f' g' : E} {t : ℝ}
    (hf : 𝕋.HasVectorDeltaDerivAt f f' t) (hg : 𝕋.HasVectorDeltaDerivAt g g' t) :
    𝕋.HasVectorDeltaDerivAt (fun s ↦ f s + g s) (f' + g') t := by
  refine ⟨hf.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, Hf⟩ := hf.2 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, Hg⟩ := hg.2 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hsT hdist ↦ ?_⟩
  have hbf := Hf s hsT (hdist.trans_le (min_le_left _ _))
  have hbg := Hg s hsT (hdist.trans_le (min_le_right _ _))
  have hrew :
      (f (𝕋.sigma t) + g (𝕋.sigma t)) - (f s + g s) - (𝕋.sigma t - s) • (f' + g') =
        (f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f') +
          (g (𝕋.sigma t) - g s - (𝕋.sigma t - s) • g') := by
    rw [smul_add]; abel
  calc
    ‖(f (𝕋.sigma t) + g (𝕋.sigma t)) - (f s + g s) - (𝕋.sigma t - s) • (f' + g')‖
        = ‖(f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f') +
            (g (𝕋.sigma t) - g s - (𝕋.sigma t - s) • g')‖ := by rw [hrew]
    _ ≤ ‖f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f'‖ +
          ‖g (𝕋.sigma t) - g s - (𝕋.sigma t - s) • g'‖ := norm_add_le _ _
    _ ≤ ε * |𝕋.sigma t - s| := by linarith

/-- Negation rule for `HasVectorDeltaDerivAt`. -/
theorem HasVectorDeltaDerivAt.neg {𝕋 : TimeScale} {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : 𝕋.HasVectorDeltaDerivAt f f' t) :
    𝕋.HasVectorDeltaDerivAt (fun s ↦ -f s) (-f') t := by
  refine ⟨hf.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, Hf⟩ := hf.2 ε hε
  refine ⟨δ, hδ, fun s hsT hdist ↦ ?_⟩
  have hrew :
      -f (𝕋.sigma t) - -f s - (𝕋.sigma t - s) • -f' =
        -(f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f') := by
    rw [smul_neg]; abel
  rw [hrew, norm_neg]; exact Hf s hsT hdist

/-- Subtraction rule for `HasVectorDeltaDerivAt`. -/
theorem HasVectorDeltaDerivAt.sub {𝕋 : TimeScale} {f g : ℝ → E} {f' g' : E} {t : ℝ}
    (hf : 𝕋.HasVectorDeltaDerivAt f f' t) (hg : 𝕋.HasVectorDeltaDerivAt g g' t) :
    𝕋.HasVectorDeltaDerivAt (fun s ↦ f s - g s) (f' - g') t := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Real scalar multiplication rule for `HasVectorDeltaDerivAt`. -/
theorem HasVectorDeltaDerivAt.const_smul {𝕋 : TimeScale} {f : ℝ → E} {f' : E} {t : ℝ}
    (c : ℝ) (hf : 𝕋.HasVectorDeltaDerivAt f f' t) :
    𝕋.HasVectorDeltaDerivAt (fun s ↦ c • f s) (c • f') t := by
  by_cases hc : c = 0
  · subst hc; simpa using hasVectorDeltaDerivAt_const hf.1 (0 : E)
  · have habs : 0 < |c| := abs_pos.mpr hc
    refine ⟨hf.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, Hf⟩ := hf.2 (ε / |c|) (div_pos hε habs)
    refine ⟨δ, hδ, fun s hsT hdist ↦ ?_⟩
    have hb := Hf s hsT hdist
    have hrew :
        c • f (𝕋.sigma t) - c • f s - (𝕋.sigma t - s) • (c • f') =
          c • (f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f') := by
      rw [smul_sub, smul_sub, smul_comm]
    rw [hrew, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f'‖
        ≤ |c| * (ε / |c| * |𝕋.sigma t - s|) := mul_le_mul_of_nonneg_left hb (abs_nonneg c)
      _ = ε * |𝕋.sigma t - s| := by field_simp [habs.ne']

/-- `RCLike` scalar multiplication rule for `HasVectorDeltaDerivAt` (covering `ℂ`-vector
spaces). -/
theorem HasVectorDeltaDerivAt.const_smul_rclike {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {𝕋 : TimeScale} {f : ℝ → E} {f' : E} {t : ℝ}
    (c : 𝕜) (hf : 𝕋.HasVectorDeltaDerivAt f f' t) :
    𝕋.HasVectorDeltaDerivAt (fun s ↦ c • f s) (c • f') t := by
  by_cases hc : c = 0
  · subst hc; simpa using hasVectorDeltaDerivAt_const hf.1 (0 : E)
  · have hnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine ⟨hf.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, Hf⟩ := hf.2 (ε / ‖c‖) (div_pos hε hnorm)
    refine ⟨δ, hδ, fun s hsT hdist ↦ ?_⟩
    have hb := Hf s hsT hdist
    have hrew :
        c • f (𝕋.sigma t) - c • f s - (𝕋.sigma t - s) • (c • f') =
          c • (f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f') := by
      rw [smul_sub, smul_sub, smul_comm]
    rw [hrew, norm_smul]
    calc ‖c‖ * ‖f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f'‖
        ≤ ‖c‖ * (ε / ‖c‖ * |𝕋.sigma t - s|) := mul_le_mul_of_nonneg_left hb (norm_nonneg c)
      _ = ε * |𝕋.sigma t - s| := by field_simp [hnorm.ne']

/-- Congruence along `𝕋` for `HasVectorDeltaDerivAt`. -/
theorem HasVectorDeltaDerivAt.congr_on {𝕋 : TimeScale} {f g : ℝ → E} {f' : E} {t : ℝ}
    (h : ∀ s ∈ 𝕋, f s = g s) (hf : 𝕋.HasVectorDeltaDerivAt f f' t) :
    𝕋.HasVectorDeltaDerivAt g f' t := by
  rw [hasVectorDeltaDerivAt_def]
  have h1 : t ∈ 𝕋.kappaTop := hf.mem_kappaTop
  refine ⟨h1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, H⟩ := ((hasVectorDeltaDerivAt_def 𝕋 f f' t).mp hf).2 ε hε
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  rw [← h _ (𝕋.sigma_mem (𝕋.kappaTop_subset_carrier h1)), ← h s hs]
  exact H s hs hdist

/-- Sum rule for `vectorDeltaDeriv`. -/
theorem vectorDeltaDeriv_add {𝕋 : TimeScale} {f g : ℝ → E} {t : ℝ}
    (hf : 𝕋.VectorDeltaDifferentiableAt f t) (hg : 𝕋.VectorDeltaDifferentiableAt g t) :
    𝕋.vectorDeltaDeriv (fun s ↦ f s + g s) t =
      𝕋.vectorDeltaDeriv f t + 𝕋.vectorDeltaDeriv g t :=
  (hf.hasVectorDeltaDerivAt.add hg.hasVectorDeltaDerivAt).vectorDeltaDeriv_eq

/-- Negation rule for `vectorDeltaDeriv`. -/
@[simp]
theorem vectorDeltaDeriv_neg (𝕋 : TimeScale) (f : ℝ → E) (t : ℝ) :
    𝕋.vectorDeltaDeriv (fun s ↦ -f s) t = -𝕋.vectorDeltaDeriv f t := by
  by_cases hf : 𝕋.VectorDeltaDifferentiableAt f t
  · exact hf.hasVectorDeltaDerivAt.neg.vectorDeltaDeriv_eq
  · have hnf : ¬ 𝕋.VectorDeltaDifferentiableAt (fun s ↦ -f s) t :=
      fun ⟨g', hg'⟩ ↦ hf ⟨-g', by simpa using hg'.neg⟩
    classical rw [vectorDeltaDeriv_def, vectorDeltaDeriv_def]
    have h1 : ¬ ∃ f', 𝕋.HasVectorDeltaDerivAt (fun s ↦ -f s) f' t := hnf
    have h2 : ¬ ∃ f', 𝕋.HasVectorDeltaDerivAt f f' t := hf
    split_ifs; simp

/-- Subtraction rule for `vectorDeltaDeriv`. -/
theorem vectorDeltaDeriv_sub {𝕋 : TimeScale} {f g : ℝ → E} {t : ℝ}
    (hf : 𝕋.VectorDeltaDifferentiableAt f t) (hg : 𝕋.VectorDeltaDifferentiableAt g t) :
    𝕋.vectorDeltaDeriv (fun s ↦ f s - g s) t =
      𝕋.vectorDeltaDeriv f t - 𝕋.vectorDeltaDeriv g t :=
  (hf.hasVectorDeltaDerivAt.sub hg.hasVectorDeltaDerivAt).vectorDeltaDeriv_eq

/-- Real scalar multiplication rule for `vectorDeltaDeriv`. -/
theorem vectorDeltaDeriv_const_smul (𝕋 : TimeScale) (c : ℝ) (f : ℝ → E) (t : ℝ) :
    𝕋.vectorDeltaDeriv (fun s ↦ c • f s) t = c • 𝕋.vectorDeltaDeriv f t := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : 𝕋.VectorDeltaDifferentiableAt f t
    · exact (hf.hasVectorDeltaDerivAt.const_smul c).vectorDeltaDeriv_eq
    · have hnf : ¬ 𝕋.VectorDeltaDifferentiableAt (fun s ↦ c • f s) t := by
        rintro ⟨g', hg'⟩; refine hf ⟨c⁻¹ • g', ?_⟩
        simpa [inv_smul_smul₀ hc] using hg'.const_smul c⁻¹
      classical rw [vectorDeltaDeriv_def, vectorDeltaDeriv_def]
      have h1 : ¬ ∃ f', 𝕋.HasVectorDeltaDerivAt (fun s ↦ c • f s) f' t := hnf
      have h2 : ¬ ∃ f', 𝕋.HasVectorDeltaDerivAt f f' t := hf
      split_ifs; simp

end DeltaDeriv

section Algebra

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- Product rule for `HasVectorDeltaDerivAt` over a commutative normed `ℝ`-algebra:
`(f * g)^Δ(t) = f^Δ(t) * g(t) + f(σ(t)) * g^Δ(t)`. -/
theorem HasVectorDeltaDerivAt.mul {𝕋 : TimeScale} {f g : ℝ → A} {f' g' : A} {t : ℝ}
    (hf : 𝕋.HasVectorDeltaDerivAt f f' t) (hg : 𝕋.HasVectorDeltaDerivAt g g' t) :
    𝕋.HasVectorDeltaDerivAt (fun s ↦ f s * g s) (f' * g t + f (𝕋.sigma t) * g') t := by
  refine ⟨hf.1, fun ε hε ↦ ?_⟩
  let Mf : ℝ := ‖f (𝕋.sigma t)‖ + 1
  let Mg : ℝ := ‖g t‖ + 1 + ‖f'‖ + 1
  have hMf : 0 < Mf := by positivity
  have hMg : 0 < Mg := by positivity
  let ε₁ : ℝ := min 1 (ε / (3 * Mg))
  let ε₂ : ℝ := ε / (3 * Mf)
  obtain ⟨δ₁, hδ₁, Hf⟩ := hf.2 ε₁ (lt_min one_pos (div_pos hε (by positivity)))
  obtain ⟨δ₂, hδ₂, Hg⟩ := hg.2 ε₂ (div_pos hε (by positivity))
  have hcontg := hg.continuousWithinAt
  rw [Metric.continuousWithinAt_iff] at hcontg
  let η : ℝ := min 1 (ε / (3 * (‖f'‖ + 1)))
  obtain ⟨δ₃, hδ₃, Hcg⟩ := hcontg η (lt_min one_pos (div_pos hε (by positivity)))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun s hsT hdist ↦ ?_⟩
  have hbf := Hf s hsT (hdist.trans_le (min_le_left _ _))
  have hbg := Hg s hsT (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hsδ₃ : dist s t < δ₃ := by
    rw [Real.dist_eq]; exact hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hgs_gt : ‖g s - g t‖ < η := by simpa [dist_eq_norm] using Hcg hsT hsδ₃
  have hgs_bound : ‖g s‖ ≤ ‖g t‖ + 1 := by
    have hlt1 : ‖g s - g t‖ < 1 := hgs_gt.trans_le (min_le_left _ _)
    have htri : ‖g s‖ ≤ ‖g t‖ + ‖g s - g t‖ := by simpa using norm_add_le (g t) (g s - g t)
    linarith
  let Rf : A := f (𝕋.sigma t) - f s - (𝕋.sigma t - s) • f'
  let Rg : A := g (𝕋.sigma t) - g s - (𝕋.sigma t - s) • g'
  have hident :
      f (𝕋.sigma t) * g (𝕋.sigma t) - f s * g s -
          (𝕋.sigma t - s) • (f' * g t + f (𝕋.sigma t) * g') =
        Rf * g s + f (𝕋.sigma t) * Rg + ((𝕋.sigma t - s) • f') * (g s - g t) := by
    dsimp [Rf, Rg]; simp only [Algebra.smul_def]; ring
  have hterm1 : ‖Rf * g s‖ ≤ ε / 3 * |𝕋.sigma t - s| := by
    have hε₁_le : ε₁ ≤ ε / (3 * Mg) := min_le_right _ _
    have hgs_le_Mg : ‖g s‖ ≤ Mg := by dsimp [Mg]; linarith [norm_nonneg f']
    calc ‖Rf * g s‖ ≤ ‖Rf‖ * ‖g s‖ := norm_mul_le _ _
      _ ≤ (ε₁ * |𝕋.sigma t - s|) * Mg :=
            mul_le_mul hbf hgs_le_Mg (norm_nonneg _) (by positivity)
      _ ≤ (ε / (3 * Mg) * |𝕋.sigma t - s|) * Mg := by gcongr
      _ = ε / 3 * |𝕋.sigma t - s| := by field_simp [hMg.ne']
  have hterm2 : ‖f (𝕋.sigma t) * Rg‖ ≤ ε / 3 * |𝕋.sigma t - s| := by
    have hf_le_Mf : ‖f (𝕋.sigma t)‖ ≤ Mf := by dsimp [Mf]; linarith
    calc ‖f (𝕋.sigma t) * Rg‖ ≤ ‖f (𝕋.sigma t)‖ * ‖Rg‖ := norm_mul_le _ _
      _ ≤ Mf * (ε₂ * |𝕋.sigma t - s|) := mul_le_mul hf_le_Mf hbg (norm_nonneg _) hMf.le
      _ = ε / 3 * |𝕋.sigma t - s| := by dsimp [ε₂]; field_simp [hMf.ne']
  have hterm3 :
      ‖((𝕋.sigma t - s) • f') * (g s - g t)‖ ≤ ε / 3 * |𝕋.sigma t - s| := by
    have hgs_le : ‖g s - g t‖ ≤ ε / (3 * (‖f'‖ + 1)) := hgs_gt.le.trans (min_le_right _ _)
    have hf'_le : ‖f'‖ ≤ ‖f'‖ + 1 := by linarith
    have hpos : (‖f'‖ + 1) ≠ 0 := by positivity
    calc ‖((𝕋.sigma t - s) • f') * (g s - g t)‖
        ≤ ‖(𝕋.sigma t - s) • f'‖ * ‖g s - g t‖ := norm_mul_le _ _
      _ = |𝕋.sigma t - s| * (‖f'‖ * ‖g s - g t‖) := by
            rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      _ ≤ |𝕋.sigma t - s| * ((‖f'‖ + 1) * (ε / (3 * (‖f'‖ + 1)))) := by gcongr
      _ = ε / 3 * |𝕋.sigma t - s| := by field_simp [hpos]
  calc
    ‖f (𝕋.sigma t) * g (𝕋.sigma t) - f s * g s -
        (𝕋.sigma t - s) • (f' * g t + f (𝕋.sigma t) * g')‖
        = ‖Rf * g s + f (𝕋.sigma t) * Rg + ((𝕋.sigma t - s) • f') * (g s - g t)‖ := by
            rw [hident]
    _ ≤ ‖Rf * g s‖ + ‖f (𝕋.sigma t) * Rg‖ + ‖((𝕋.sigma t - s) • f') * (g s - g t)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ε * |𝕋.sigma t - s| := by linarith

/-- Symmetric product rule for `HasVectorDeltaDerivAt`:
`(f * g)^Δ(t) = f(t) * g^Δ(t) + f^Δ(t) * g(σ(t))`. -/
theorem HasVectorDeltaDerivAt.mul' {𝕋 : TimeScale} {f g : ℝ → A} {f' g' : A} {t : ℝ}
    (hf : 𝕋.HasVectorDeltaDerivAt f f' t) (hg : 𝕋.HasVectorDeltaDerivAt g g' t) :
    𝕋.HasVectorDeltaDerivAt (fun s ↦ f s * g s) (f t * g' + f' * g (𝕋.sigma t)) t := by
  have h := hg.mul hf
  have hfn : (fun s ↦ g s * f s) = (fun s ↦ f s * g s) := funext fun s ↦ mul_comm _ _
  have hval : g' * f t + g (𝕋.sigma t) * f' = f t * g' + f' * g (𝕋.sigma t) := by ring
  rwa [hfn, hval] at h

/-- Product rule for `vectorDeltaDeriv`. -/
theorem vectorDeltaDeriv_mul {𝕋 : TimeScale} {f g : ℝ → A} {t : ℝ}
    (hf : 𝕋.VectorDeltaDifferentiableAt f t) (hg : 𝕋.VectorDeltaDifferentiableAt g t) :
    𝕋.vectorDeltaDeriv (fun s ↦ f s * g s) t =
      𝕋.vectorDeltaDeriv f t * g t + f (𝕋.sigma t) * 𝕋.vectorDeltaDeriv g t :=
  (hf.hasVectorDeltaDerivAt.mul hg.hasVectorDeltaDerivAt).vectorDeltaDeriv_eq

/-- Symmetric product rule for `vectorDeltaDeriv`. -/
theorem vectorDeltaDeriv_mul' {𝕋 : TimeScale} {f g : ℝ → A} {t : ℝ}
    (hf : 𝕋.VectorDeltaDifferentiableAt f t) (hg : 𝕋.VectorDeltaDifferentiableAt g t) :
    𝕋.vectorDeltaDeriv (fun s ↦ f s * g s) t =
      f t * 𝕋.vectorDeltaDeriv g t + 𝕋.vectorDeltaDeriv f t * g (𝕋.sigma t) :=
  (hf.hasVectorDeltaDerivAt.mul' hg.hasVectorDeltaDerivAt).vectorDeltaDeriv_eq

/-- Restriction of `HasVectorDeltaDerivAt` from `𝕋` to `𝕋.kappa hne`. -/
theorem HasVectorDeltaDerivAt.to_kappa {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕋 : TimeScale} {hne : 𝕋.kappaTop.Nonempty} {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : 𝕋.HasVectorDeltaDerivAt f f' t) (ht : t ∈ (𝕋.kappa hne).kappaTop)
    (hfw : (𝕋.kappa hne).sigma t = 𝕋.sigma t) :
    (𝕋.kappa hne).HasVectorDeltaDerivAt f f' t := by
  refine ⟨ht, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, Hf⟩ := hf.2 ε hε
  exact ⟨δ, hδ, fun s hsK hdist ↦ by
    rw [hfw]; exact Hf s (𝕋.kappaTop_subset_carrier (mem_kappa.mp hsK)) hdist⟩

/-- Wronskian `Δ`-derivative identity `(u * v^Δ - u^Δ * v)^Δ(t) = u(σ(t)) * v'' - u'' * v(σ(t))`
on `𝕋.kappa hne`. -/
theorem hasVectorDeltaDerivAt_wronskian {𝕋 : TimeScale} {hne : 𝕋.kappaTop.Nonempty}
    {u v : ℝ → A} {u'' v'' : A} {t : ℝ}
    (hu : 𝕋.VectorDeltaDifferentiableAt u t) (hv : 𝕋.VectorDeltaDifferentiableAt v t)
    (hu'' : (𝕋.kappa hne).HasVectorDeltaDerivAt (𝕋.vectorDeltaDeriv u) u'' t)
    (hv'' : (𝕋.kappa hne).HasVectorDeltaDerivAt (𝕋.vectorDeltaDeriv v) v'' t)
    (hfw : (𝕋.kappa hne).sigma t = 𝕋.sigma t) :
    (𝕋.kappa hne).HasVectorDeltaDerivAt
      (fun s ↦ u s * 𝕋.vectorDeltaDeriv v s - 𝕋.vectorDeltaDeriv u s * v s)
      (u (𝕋.sigma t) * v'' - u'' * v (𝕋.sigma t)) t := by
  have huK := hu.hasVectorDeltaDerivAt.to_kappa hu''.1 hfw
  have hvK := hv.hasVectorDeltaDerivAt.to_kappa hv''.1 hfw
  have hsub := (huK.mul hv'').sub (hu''.mul' hvK)
  rw [hfw] at hsub
  convert hsub using 1; ring

/-- Reversed-sign Wronskian `Δ`-derivative identity
`(u^Δ * v - u * v^Δ)^Δ(t) = u'' * v(σ(t)) - u(σ(t)) * v''` on `𝕋.kappa hne`. -/
theorem hasVectorDeltaDerivAt_wronskian' {𝕋 : TimeScale} {hne : 𝕋.kappaTop.Nonempty}
    {u v : ℝ → A} {u'' v'' : A} {t : ℝ}
    (hu : 𝕋.VectorDeltaDifferentiableAt u t) (hv : 𝕋.VectorDeltaDifferentiableAt v t)
    (hu'' : (𝕋.kappa hne).HasVectorDeltaDerivAt (𝕋.vectorDeltaDeriv u) u'' t)
    (hv'' : (𝕋.kappa hne).HasVectorDeltaDerivAt (𝕋.vectorDeltaDeriv v) v'' t)
    (hfw : (𝕋.kappa hne).sigma t = 𝕋.sigma t) :
    (𝕋.kappa hne).HasVectorDeltaDerivAt
      (fun s ↦ 𝕋.vectorDeltaDeriv u s * v s - u s * 𝕋.vectorDeltaDeriv v s)
      (u'' * v (𝕋.sigma t) - u (𝕋.sigma t) * v'') t := by
  have h := (hasVectorDeltaDerivAt_wronskian hu hv hu'' hv'' hfw).neg
  convert h using 1
  · ext s; ring
  · ring

end Algebra

end TimeScale
