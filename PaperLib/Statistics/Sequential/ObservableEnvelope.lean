module

public import PaperLib.Statistics.Sequential.StitchedBoundary
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Observable Anytime-Valid Envelopes and Recursive Envelope Induction

Building on `PaperLib.Statistics.Sequential.StitchedBoundary` and
`TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic`, this module develops paper-independent
observable anytime-valid boundary operators, closed-form explicit boundary functions,
gamma-exponential mixture envelope helpers, and the deterministic and probabilistic recursive
envelope induction principle under standard Lean axioms:

- **Observable cumulant and boundary operators**: `obsCumulant`, the continuous mixture boundary
  `obsMixBoundary`, the discrete mixture boundary `obsDmBoundary`, the stitching boundary
  `obsStitchBoundary`, and the product-betting boundary `obsBetBoundary`, parameterized by an
  arbitrary scale domain `dom : Set ℝ` so both variance-dependent and deterministic domains are
  uniformly covered.
- **Closed-form anytime-valid boundaries**: `closedFormNormalMix`, `closedFormQ`,
  `closedFormSubGaussStitch`, and `closedFormSubGammaStitch`, together with nonnegativity and
  monotonicity in the variance proxy.
- **Gamma-exponential mixture helpers**: `geA`, `geQ`, `geKappa`, `geMixRatio`, `geL0`, `geL`,
  `geD`, and `geExplicitUpper`, with positivity, threshold ordering, and nonnegativity of `geD`.
- **Recursive envelope induction**: the deterministic pathwise induction theorem
  `forall_le_of_recursive_envelope`, its measure-theoretic probability bounds
  `measure_exists_gt_recursive_envelope_le` and `measureReal_exists_gt_recursive_envelope_le`,
  and a concrete nontrivial witness `exists_nontrivial_recursive_envelope`.

## Main declarations

- `ProbabilityTheory.obsCumulant`, `ProbabilityTheory.obsMixBoundary`,
  `ProbabilityTheory.obsDmBoundary`, `ProbabilityTheory.obsStitchBoundary`,
  `ProbabilityTheory.obsBetBoundary`.
- `ProbabilityTheory.closedFormNormalMix`, `ProbabilityTheory.closedFormQ`,
  `ProbabilityTheory.closedFormSubGaussStitch`, `ProbabilityTheory.closedFormSubGammaStitch`.
- `ProbabilityTheory.geA`, `ProbabilityTheory.geQ`, `ProbabilityTheory.geKappa`,
  `ProbabilityTheory.geMixRatio`, `ProbabilityTheory.geL0`, `ProbabilityTheory.geL`,
  `ProbabilityTheory.geD`, `ProbabilityTheory.geExplicitUpper`.
- `ProbabilityTheory.forall_le_of_recursive_envelope`,
  `ProbabilityTheory.measure_exists_gt_recursive_envelope_le`,
  `ProbabilityTheory.measureReal_exists_gt_recursive_envelope_le`,
  `ProbabilityTheory.exists_nontrivial_recursive_envelope`.
-/

public section

open Filter Function Set MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Observable cumulants -/

section ObsCumulant

/-- The observable cumulant sum `∑ s ∈ Finset.Ico 1 (t + 1), ν s * ψ (l * M s)` accumulated
over steps `1, ..., t`. -/
noncomputable def obsCumulant (ψ : ℝ → ℝ) (M ν : ℕ → ℝ) (t : ℕ) (l : ℝ) : ℝ :=
  ∑ s ∈ Finset.Ico 1 (t + 1), ν s * ψ (l * M s)

/-- Definitional expansion of `obsCumulant` as a function of the tilt parameter `l`. -/
lemma obsCumulant_def (ψ : ℝ → ℝ) (M ν : ℕ → ℝ) (t : ℕ) :
    obsCumulant ψ M ν t = fun l ↦ ∑ s ∈ Finset.Ico 1 (t + 1), ν s * ψ (l * M s) := by
  rfl

/-- Pointwise evaluation of `obsCumulant`. -/
@[simp, grind =]
lemma obsCumulant_apply (ψ : ℝ → ℝ) (M ν : ℕ → ℝ) (t : ℕ) (l : ℝ) :
    obsCumulant ψ M ν t l = ∑ s ∈ Finset.Ico 1 (t + 1), ν s * ψ (l * M s) := by
  rfl

/-- At horizon `0`, `obsCumulant` vanishes identically. -/
@[simp, grind =]
lemma obsCumulant_zero (ψ : ℝ → ℝ) (M ν : ℕ → ℝ) : obsCumulant ψ M ν 0 = 0 := by
  ext l
  simp

/-- One-step update for `obsCumulant`. -/
lemma obsCumulant_succ (ψ : ℝ → ℝ) (M ν : ℕ → ℝ) (t : ℕ) (l : ℝ) :
    obsCumulant ψ M ν (t + 1) l =
      obsCumulant ψ M ν t l + ν (t + 1) * ψ (l * M (t + 1)) := by
  simp only [obsCumulant_apply]
  exact Finset.sum_Ico_succ_top (Nat.le_add_left 1 t) (fun s ↦ ν s * ψ (l * M s))

/-- Nonnegativity of `obsCumulant` when both weights `ν s` and `ψ (l * M s)` are nonnegative on
`Finset.Ico 1 (t + 1)`. -/
theorem obsCumulant_nonneg {ψ : ℝ → ℝ} {M ν : ℕ → ℝ} {t : ℕ} {l : ℝ}
    (hν : ∀ s ∈ Finset.Ico 1 (t + 1), 0 ≤ ν s)
    (hψ : ∀ s ∈ Finset.Ico 1 (t + 1), 0 ≤ ψ (l * M s)) :
    0 ≤ obsCumulant ψ M ν t l := by
  rw [obsCumulant_apply]
  exact Finset.sum_nonneg fun s hs ↦ mul_nonneg (hν s hs) (hψ s hs)

/-- Monotonicity of `obsCumulant` in the horizon `t` under nonnegative increments on
`Finset.Ico (t₁ + 1) (t₂ + 1)`. -/
theorem obsCumulant_mono {ψ : ℝ → ℝ} {M ν : ℕ → ℝ} {t₁ t₂ : ℕ} {l : ℝ} (ht : t₁ ≤ t₂)
    (hν : ∀ s ∈ Finset.Ico (t₁ + 1) (t₂ + 1), 0 ≤ ν s)
    (hψ : ∀ s ∈ Finset.Ico (t₁ + 1) (t₂ + 1), 0 ≤ ψ (l * M s)) :
    obsCumulant ψ M ν t₁ l ≤ obsCumulant ψ M ν t₂ l := by
  simp only [obsCumulant_apply]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_right (Nat.add_le_add_right ht 1)) fun s hs₁ hs₂ ↦ ?_
  have hs : s ∈ Finset.Ico (t₁ + 1) (t₂ + 1) := by
    rw [Finset.mem_Ico] at hs₁ hs₂ ⊢
    omega
  exact mul_nonneg (hν s hs) (hψ s hs)

end ObsCumulant

/-! ### Observable boundary operators -/

section ObsBoundaries

/-- The continuous-mixture observable boundary induced by a mixing measure `F` on `dom : Set ℝ`
and a cumulant function `K : ℝ → ℝ` at level `α`. -/
noncomputable def obsMixBoundary (F : Measure ℝ) (dom : Set ℝ) (K : ℝ → ℝ) (α : ℝ) : ℝ :=
  sSup {x : ℝ |
    ∫⁻ l in dom, ENNReal.ofReal (Real.exp (l * x - K l)) ∂F < ENNReal.ofReal (1 / α)}

/-- Definitional expansion of `obsMixBoundary` as a function of `α`. -/
lemma obsMixBoundary_def (F : Measure ℝ) (dom : Set ℝ) (K : ℝ → ℝ) :
    obsMixBoundary F dom K = fun α ↦ sSup {x : ℝ |
      ∫⁻ l in dom, ENNReal.ofReal (Real.exp (l * x - K l)) ∂F < ENNReal.ofReal (1 / α)} := by
  rfl

/-- Pointwise evaluation of `obsMixBoundary`. -/
@[simp, grind =]
lemma obsMixBoundary_apply (F : Measure ℝ) (dom : Set ℝ) (K : ℝ → ℝ) (α : ℝ) :
    obsMixBoundary F dom K α = sSup {x : ℝ |
      ∫⁻ l in dom, ENNReal.ofReal (Real.exp (l * x - K l)) ∂F < ENNReal.ofReal (1 / α)} := by
  rfl

/-- `obsMixBoundary` is monotone in the cumulant `K` on measurable `dom`, provided the `K₁`-level
set is nonempty and the `K₂`-level set is bounded above. -/
theorem obsMixBoundary_mono_cumulant {F : Measure ℝ} {dom : Set ℝ} {K₁ K₂ : ℝ → ℝ} {α : ℝ}
    (hdom : MeasurableSet dom) (hK : ∀ l ∈ dom, K₁ l ≤ K₂ l)
    (hne : {x : ℝ |
      ∫⁻ l in dom, ENNReal.ofReal (Real.exp (l * x - K₁ l)) ∂F < ENNReal.ofReal (1 / α)}.Nonempty)
    (hbdd : BddAbove {x : ℝ |
      ∫⁻ l in dom, ENNReal.ofReal (Real.exp (l * x - K₂ l)) ∂F < ENNReal.ofReal (1 / α)}) :
    obsMixBoundary F dom K₁ α ≤ obsMixBoundary F dom K₂ α := by
  simp only [obsMixBoundary_apply]
  refine csSup_le_csSup hbdd hne fun x hx ↦ ?_
  have hle : ∫⁻ l in dom, ENNReal.ofReal (Real.exp (l * x - K₂ l)) ∂F ≤
      ∫⁻ l in dom, ENNReal.ofReal (Real.exp (l * x - K₁ l)) ∂F := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hdom] with l hl
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sub_le_sub_left (hK l hl) _))
  exact hle.trans_lt hx

/-- `obsMixBoundary` is antitone in the confidence level `α`, provided the `α₂`-level set is
nonempty and the `α₁`-level set is bounded above. -/
theorem obsMixBoundary_antitone_alpha {F : Measure ℝ} {dom : Set ℝ} {K : ℝ → ℝ} {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂)
    (hne : {x : ℝ |
      ∫⁻ l in dom, ENNReal.ofReal (Real.exp (l * x - K l)) ∂F < ENNReal.ofReal (1 / α₂)}.Nonempty)
    (hbdd : BddAbove {x : ℝ |
      ∫⁻ l in dom, ENNReal.ofReal (Real.exp (l * x - K l)) ∂F < ENNReal.ofReal (1 / α₁)}) :
    obsMixBoundary F dom K α₂ ≤ obsMixBoundary F dom K α₁ := by
  simp only [obsMixBoundary_apply]
  refine csSup_le_csSup hbdd hne fun x hx ↦ ?_
  exact hx.trans_le (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left zero_le_one hα₁ hα))

/-- If `dom ⊆ [0, ∞)` is measurable and some threshold `y` pushes the mixture integral to at least
`ENNReal.ofReal (1 / α)`, then `y` bounds the `obsMixBoundary` acceptance set above. -/
theorem obsMixBoundary_set_bddAbove_of_exists_le {F : Measure ℝ} {dom : Set ℝ} {K : ℝ → ℝ}
    {α y : ℝ} (hdom_meas : MeasurableSet dom) (hdom_nn : ∀ l ∈ dom, 0 ≤ l)
    (hy : ENNReal.ofReal (1 / α) ≤
      ∫⁻ l in dom, ENNReal.ofReal (Real.exp (l * y - K l)) ∂F) :
    BddAbove {x : ℝ |
      ∫⁻ l in dom, ENNReal.ofReal (Real.exp (l * x - K l)) ∂F < ENNReal.ofReal (1 / α)} := by
  refine ⟨y, fun x hx ↦ ?_⟩
  by_contra! hxy
  have hle : ∫⁻ l in dom, ENNReal.ofReal (Real.exp (l * y - K l)) ∂F ≤
      ∫⁻ l in dom, ENNReal.ofReal (Real.exp (l * x - K l)) ∂F := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hdom_meas] with l hl
    exact ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left hxy.le (hdom_nn l hl)) _))
  exact (hy.trans hle).not_gt hx

/-- Any point `x` whose mixture integral is strictly below `ENNReal.ofReal (1 / α)` lies below
`obsMixBoundary F dom K α`, assuming the sublevel set is bounded above. -/
theorem le_obsMixBoundary_of_lt {F : Measure ℝ} {dom : Set ℝ} {K : ℝ → ℝ} {α x : ℝ}
    (hbdd : BddAbove {y : ℝ |
      ∫⁻ l in dom, ENNReal.ofReal (Real.exp (l * y - K l)) ∂F < ENNReal.ofReal (1 / α)})
    (hx : ∫⁻ l in dom, ENNReal.ofReal (Real.exp (l * x - K l)) ∂F < ENNReal.ofReal (1 / α)) :
    x ≤ obsMixBoundary F dom K α := by
  rw [obsMixBoundary_apply]
  exact le_csSup hbdd hx

/-- The discrete-mixture observable boundary induced by grid points `lam : ℕ → ℝ`, mixture weights
`p : ℕ → ℝ`, scale domain `dom : Set ℝ`, and cumulant `K : ℝ → ℝ` at level `α`. -/
noncomputable def obsDmBoundary (dom : Set ℝ) (lam p : ℕ → ℝ) (K : ℝ → ℝ) (α : ℝ) : ℝ :=
  sSup {x : ℝ | (∑' k : ℕ, (lam ⁻¹' dom).indicator
    (fun j ↦ ENNReal.ofReal (p j * Real.exp (lam j * x - K (lam j)))) k) <
      ENNReal.ofReal (1 / α)}

/-- Definitional expansion of `obsDmBoundary` as a function of `α`. -/
lemma obsDmBoundary_def (dom : Set ℝ) (lam p : ℕ → ℝ) (K : ℝ → ℝ) :
    obsDmBoundary dom lam p K = fun α ↦ sSup {x : ℝ | (∑' k : ℕ, (lam ⁻¹' dom).indicator
      (fun j ↦ ENNReal.ofReal (p j * Real.exp (lam j * x - K (lam j)))) k) <
        ENNReal.ofReal (1 / α)} := by
  rfl

/-- Pointwise evaluation of `obsDmBoundary`. -/
@[simp, grind =]
lemma obsDmBoundary_apply (dom : Set ℝ) (lam p : ℕ → ℝ) (K : ℝ → ℝ) (α : ℝ) :
    obsDmBoundary dom lam p K α = sSup {x : ℝ | (∑' k : ℕ, (lam ⁻¹' dom).indicator
      (fun j ↦ ENNReal.ofReal (p j * Real.exp (lam j * x - K (lam j)))) k) <
        ENNReal.ofReal (1 / α)} := by
  rfl

/-- `obsDmBoundary` is monotone in the cumulant `K` on `dom`, provided the `K₁`-level set is
nonempty and the `K₂`-level set is bounded above. -/
theorem obsDmBoundary_mono_cumulant {dom : Set ℝ} {lam p : ℕ → ℝ} {K₁ K₂ : ℝ → ℝ} {α : ℝ}
    (hK : ∀ k, lam k ∈ dom → K₁ (lam k) ≤ K₂ (lam k))
    (hne : {x : ℝ | (∑' k : ℕ, (lam ⁻¹' dom).indicator
      (fun j ↦ ENNReal.ofReal (p j * Real.exp (lam j * x - K₁ (lam j)))) k) <
        ENNReal.ofReal (1 / α)}.Nonempty)
    (hbdd : BddAbove {x : ℝ | (∑' k : ℕ, (lam ⁻¹' dom).indicator
      (fun j ↦ ENNReal.ofReal (p j * Real.exp (lam j * x - K₂ (lam j)))) k) <
        ENNReal.ofReal (1 / α)}) :
    obsDmBoundary dom lam p K₁ α ≤ obsDmBoundary dom lam p K₂ α := by
  simp only [obsDmBoundary_apply]
  refine csSup_le_csSup hbdd hne fun x hx ↦ ?_
  have hle : (∑' k : ℕ, (lam ⁻¹' dom).indicator
      (fun j ↦ ENNReal.ofReal (p j * Real.exp (lam j * x - K₂ (lam j)))) k) ≤
      (∑' k : ℕ, (lam ⁻¹' dom).indicator
      (fun j ↦ ENNReal.ofReal (p j * Real.exp (lam j * x - K₁ (lam j)))) k) := by
    refine tsum_le_tsum fun k ↦ ?_
    by_cases hk : lam k ∈ dom
    · simp only [Set.indicator_of_mem (Set.mem_preimage.mpr hk)]
      by_cases hp : 0 ≤ p k
      · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (sub_le_sub_left (hK k hk) _)) hp)
      · have hp' : p k ≤ 0 := (not_le.mp hp).le
        rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hp' (Real.exp_pos _).le)]
        exact bot_le
    · simp only [Set.indicator_of_notMem (Set.mem_preimage.not.mpr hk), le_rfl]
  exact hle.trans_lt hx

/-- Any point `x` whose discrete-mixture sum is strictly below `ENNReal.ofReal (1 / α)` lies below
`obsDmBoundary dom lam p K α`, assuming the sublevel set is bounded above. -/
theorem le_obsDmBoundary_of_lt {dom : Set ℝ} {lam p : ℕ → ℝ} {K : ℝ → ℝ} {α x : ℝ}
    (hbdd : BddAbove {y : ℝ | (∑' k : ℕ, (lam ⁻¹' dom).indicator
      (fun j ↦ ENNReal.ofReal (p j * Real.exp (lam j * y - K (lam j)))) k) <
        ENNReal.ofReal (1 / α)})
    (hx : (∑' k : ℕ, (lam ⁻¹' dom).indicator
      (fun j ↦ ENNReal.ofReal (p j * Real.exp (lam j * x - K (lam j)))) k) <
        ENNReal.ofReal (1 / α)) :
    x ≤ obsDmBoundary dom lam p K α := by
  rw [obsDmBoundary_apply]
  exact le_csSup hbdd hx

/-- The stitching observable boundary taking values in `EReal`: the infimum over grid points
`lam k ∈ dom` of `(log (1 / (α * p k)) + K (lam k)) / lam k`. -/
noncomputable def obsStitchBoundary (dom : Set ℝ) (lam p : ℕ → ℝ) (K : ℝ → ℝ) (α : ℝ) : EReal :=
  ⨅ (k : ℕ) (_ : lam k ∈ dom),
    (((Real.log (1 / (α * p k)) + K (lam k)) / lam k : ℝ) : EReal)

/-- Definitional expansion of `obsStitchBoundary` as a function of `α`. -/
lemma obsStitchBoundary_def (dom : Set ℝ) (lam p : ℕ → ℝ) (K : ℝ → ℝ) :
    obsStitchBoundary dom lam p K = fun α ↦ ⨅ (k : ℕ) (_ : lam k ∈ dom),
      (((Real.log (1 / (α * p k)) + K (lam k)) / lam k : ℝ) : EReal) := by
  rfl

/-- Pointwise evaluation of `obsStitchBoundary`. -/
@[simp, grind =]
lemma obsStitchBoundary_apply (dom : Set ℝ) (lam p : ℕ → ℝ) (K : ℝ → ℝ) (α : ℝ) :
    obsStitchBoundary dom lam p K α = ⨅ (k : ℕ) (_ : lam k ∈ dom),
      (((Real.log (1 / (α * p k)) + K (lam k)) / lam k : ℝ) : EReal) := by
  rfl

/-- When no grid point `lam k` lies in `dom`, `obsStitchBoundary` equals `⊤`. -/
theorem obsStitchBoundary_eq_top_of_empty {dom : Set ℝ} {lam p : ℕ → ℝ} {K : ℝ → ℝ} {α : ℝ}
    (hempty : ∀ k : ℕ, lam k ∉ dom) :
    obsStitchBoundary dom lam p K α = ⊤ := by
  simp only [obsStitchBoundary_apply, iInf_eq_top]
  intro k hk
  exact absurd hk (hempty k)

/-- Each active grid point `lam k ∈ dom` yields an upper bound on `obsStitchBoundary`. -/
theorem obsStitchBoundary_le {dom : Set ℝ} {lam p : ℕ → ℝ} {K : ℝ → ℝ} {α : ℝ} {k : ℕ}
    (hk : lam k ∈ dom) :
    obsStitchBoundary dom lam p K α ≤
      (((Real.log (1 / (α * p k)) + K (lam k)) / lam k : ℝ) : EReal) := by
  rw [obsStitchBoundary_apply]
  exact iInf₂_le k hk

/-- The discrete-mixture boundary never exceeds the stitching boundary when `0 < α`, weights and
active tilts are positive, and the discrete-mixture acceptance set is nonempty. -/
theorem obsDmBoundary_le_obsStitchBoundary {dom : Set ℝ} {lam p : ℕ → ℝ} {K : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ∀ k, lam k ∈ dom → 0 < p k) (hlam : ∀ k, lam k ∈ dom → 0 < lam k)
    (hne : {x : ℝ | (∑' k : ℕ, (lam ⁻¹' dom).indicator
      (fun j ↦ ENNReal.ofReal (p j * Real.exp (lam j * x - K (lam j)))) k) <
        ENNReal.ofReal (1 / α)}.Nonempty) :
    ((obsDmBoundary dom lam p K α : ℝ) : EReal) ≤ obsStitchBoundary dom lam p K α := by
  rw [obsDmBoundary_apply, obsStitchBoundary_apply]
  refine le_iInf fun k ↦ le_iInf fun hk ↦ ?_
  rw [EReal.coe_le_coe_iff]
  refine csSup_le hne fun x hx ↦ ?_
  have hterm : ENNReal.ofReal (p k * Real.exp (lam k * x - K (lam k))) <
      ENNReal.ofReal (1 / α) := by
    have hle := le_tsum (fun j : ℕ ↦ (lam ⁻¹' dom).indicator
      (fun m ↦ ENNReal.ofReal (p m * Real.exp (lam m * x - K (lam m)))) j) k
    rw [Set.indicator_of_mem (Set.mem_preimage.mpr hk)] at hle
    exact hle.trans_lt hx
  have hmul_lt : p k * Real.exp (lam k * x - K (lam k)) < 1 / α :=
    (ENNReal.ofReal_lt_ofReal_iff (div_pos one_pos hα)).mp hterm
  have hpk : 0 < p k := hp k hk
  have hlamk : 0 < lam k := hlam k hk
  have hexp_lt : Real.exp (lam k * x - K (lam k)) < 1 / (α * p k) := by
    have h1 := (lt_div_iff₀' hpk).mpr hmul_lt
    rwa [div_div] at h1
  have hlog_lt : lam k * x - K (lam k) < Real.log (1 / (α * p k)) := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rwa [Real.log_exp] at h1
  exact ((lt_div_iff₀' hlamk).mpr (by linarith)).le

/-- The product-betting observable boundary with scale domain `dom`, grid `lam`, weights `p`,
cumulant `J`, and `ℝ≥0∞`-valued nonnegative excess function `H`. -/
noncomputable def obsBetBoundary (dom : Set ℝ) (lam p : ℕ → ℝ) (J : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ≥0∞) (α z : ℝ) : ℝ :=
  sSup {y : ℝ | (∑' k : ℕ, (lam ⁻¹' dom).indicator (fun j ↦
    @ite _ (H (lam j) z = ⊤) (Classical.propDecidable _) ⊤
      (ENNReal.ofReal (p j * Real.exp (lam j * y - J (lam j) + (H (lam j) z).toReal))))
    k) < ENNReal.ofReal (1 / α)}

/-- Definitional expansion of `obsBetBoundary` as a function of `z`. -/
lemma obsBetBoundary_def (dom : Set ℝ) (lam p : ℕ → ℝ) (J : ℝ → ℝ) (H : ℝ → ℝ → ℝ≥0∞)
    (α : ℝ) :
    obsBetBoundary dom lam p J H α = fun z ↦ sSup {y : ℝ | (∑' k : ℕ, (lam ⁻¹' dom).indicator
      (fun j ↦ @ite _ (H (lam j) z = ⊤) (Classical.propDecidable _) ⊤
        (ENNReal.ofReal (p j * Real.exp (lam j * y - J (lam j) + (H (lam j) z).toReal))))
      k) < ENNReal.ofReal (1 / α)} := by
  rfl

/-- Pointwise evaluation of `obsBetBoundary`. -/
@[simp, grind =]
lemma obsBetBoundary_apply (dom : Set ℝ) (lam p : ℕ → ℝ) (J : ℝ → ℝ) (H : ℝ → ℝ → ℝ≥0∞)
    (α z : ℝ) :
    obsBetBoundary dom lam p J H α z = sSup {y : ℝ | (∑' k : ℕ, (lam ⁻¹' dom).indicator
      (fun j ↦ @ite _ (H (lam j) z = ⊤) (Classical.propDecidable _) ⊤
        (ENNReal.ofReal (p j * Real.exp (lam j * y - J (lam j) + (H (lam j) z).toReal))))
      k) < ENNReal.ofReal (1 / α)} := by
  rfl

/-- `obsBetBoundary` is antitone in `z` whenever `H (lam k) ·` is monotone on active grid points,
the `z₂`-level set is nonempty, and the `z₁`-level set is bounded above. -/
theorem obsBetBoundary_antitone_z {dom : Set ℝ} {lam p : ℕ → ℝ} {J : ℝ → ℝ}
    {H : ℝ → ℝ → ℝ≥0∞} {α z₁ z₂ : ℝ}
    (hH : ∀ k, lam k ∈ dom → H (lam k) z₁ ≤ H (lam k) z₂)
    (hne : {y : ℝ | (∑' k : ℕ, (lam ⁻¹' dom).indicator (fun j ↦
      @ite _ (H (lam j) z₂ = ⊤) (Classical.propDecidable _) ⊤
        (ENNReal.ofReal (p j * Real.exp (lam j * y - J (lam j) + (H (lam j) z₂).toReal))))
      k) < ENNReal.ofReal (1 / α)}.Nonempty)
    (hbdd : BddAbove {y : ℝ | (∑' k : ℕ, (lam ⁻¹' dom).indicator (fun j ↦
      @ite _ (H (lam j) z₁ = ⊤) (Classical.propDecidable _) ⊤
        (ENNReal.ofReal (p j * Real.exp (lam j * y - J (lam j) + (H (lam j) z₁).toReal))))
      k) < ENNReal.ofReal (1 / α)}) :
    obsBetBoundary dom lam p J H α z₂ ≤ obsBetBoundary dom lam p J H α z₁ := by
  classical
  simp only [obsBetBoundary_apply]
  refine csSup_le_csSup hbdd hne fun y hy ↦ ?_
  have hle : (∑' k : ℕ, (lam ⁻¹' dom).indicator (fun j ↦
      @ite _ (H (lam j) z₁ = ⊤) (Classical.propDecidable _) ⊤
        (ENNReal.ofReal (p j * Real.exp (lam j * y - J (lam j) + (H (lam j) z₁).toReal))))
      k) ≤
      (∑' k : ℕ, (lam ⁻¹' dom).indicator (fun j ↦
      @ite _ (H (lam j) z₂ = ⊤) (Classical.propDecidable _) ⊤
        (ENNReal.ofReal (p j * Real.exp (lam j * y - J (lam j) + (H (lam j) z₂).toReal))))
      k) := by
    refine tsum_le_tsum fun k ↦ ?_
    by_cases hk : lam k ∈ dom
    · simp only [Set.indicator_of_mem (Set.mem_preimage.mpr hk)]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (top_le_iff.mp (h1 ▸ hH k hk)) h2
      · exact le_top
      · by_cases hp : 0 ≤ p k
        · have htoReal : (H (lam k) z₁).toReal ≤ (H (lam k) z₂).toReal :=
            ENNReal.toReal_mono h2 (hH k hk)
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by gcongr)) hp)
        · have hp' : p k ≤ 0 := (not_le.mp hp).le
          rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hp' (Real.exp_pos _).le)]
          exact bot_le
    · simp only [Set.indicator_of_notMem (Set.mem_preimage.not.mpr hk), le_rfl]
  exact hle.trans_lt hy

/-- Any point `y` whose betting-boundary sum is strictly below `ENNReal.ofReal (1 / α)` lies below
`obsBetBoundary dom lam p J H α z`, assuming the sublevel set is bounded above. -/
theorem le_obsBetBoundary_of_lt {dom : Set ℝ} {lam p : ℕ → ℝ} {J : ℝ → ℝ}
    {H : ℝ → ℝ → ℝ≥0∞} {α z y : ℝ}
    (hbdd : BddAbove {w : ℝ | (∑' k : ℕ, (lam ⁻¹' dom).indicator (fun j ↦
      @ite _ (H (lam j) z = ⊤) (Classical.propDecidable _) ⊤
        (ENNReal.ofReal (p j * Real.exp (lam j * w - J (lam j) + (H (lam j) z).toReal))))
      k) < ENNReal.ofReal (1 / α)})
    (hy : (∑' k : ℕ, (lam ⁻¹' dom).indicator (fun j ↦
      @ite _ (H (lam j) z = ⊤) (Classical.propDecidable _) ⊤
        (ENNReal.ofReal (p j * Real.exp (lam j * y - J (lam j) + (H (lam j) z).toReal))))
      k) < ENNReal.ofReal (1 / α)) :
    y ≤ obsBetBoundary dom lam p J H α z := by
  rw [obsBetBoundary_apply]
  exact le_csSup hbdd hy

end ObsBoundaries

/-! ### Closed-form explicit boundaries -/

section ClosedFormEnvelopes

/-- The closed-form normal-mixture boundary at confidence level `α`, intrinsic regularization `ρ`,
and variance proxy `v`. -/
noncomputable def closedFormNormalMix (α ρ v : ℝ) : ℝ :=
  Real.sqrt (2 * (v + ρ) * Real.log (1 + 1 / (2 * α) * Real.sqrt ((v + ρ) / ρ)))

/-- Definitional expansion of `closedFormNormalMix` as a function of `v`. -/
lemma closedFormNormalMix_def (α ρ : ℝ) :
    closedFormNormalMix α ρ = fun v ↦
      Real.sqrt (2 * (v + ρ) * Real.log (1 + 1 / (2 * α) * Real.sqrt ((v + ρ) / ρ))) := by
  rfl

/-- Pointwise evaluation of `closedFormNormalMix`. -/
@[simp, grind =]
lemma closedFormNormalMix_apply (α ρ v : ℝ) :
    closedFormNormalMix α ρ v =
      Real.sqrt (2 * (v + ρ) * Real.log (1 + 1 / (2 * α) * Real.sqrt ((v + ρ) / ρ))) := by
  rfl

/-- `closedFormNormalMix` is everywhere nonnegative. -/
theorem closedFormNormalMix_nonneg (α ρ v : ℝ) : 0 ≤ closedFormNormalMix α ρ v :=
  Real.sqrt_nonneg _

/-- `closedFormNormalMix` is monotone in `v` for `0 < α`, `0 < ρ`, and `-ρ ≤ v₁`. -/
theorem closedFormNormalMix_mono_v {α ρ v₁ v₂ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hv₁ : -ρ ≤ v₁)
    (hv : v₁ ≤ v₂) :
    closedFormNormalMix α ρ v₁ ≤ closedFormNormalMix α ρ v₂ := by
  simp only [closedFormNormalMix_apply]
  have hvp1 : 0 ≤ v₁ + ρ := by linarith
  have hvp_le : v₁ + ρ ≤ v₂ + ρ := by linarith
  have hsqrt_le : Real.sqrt ((v₁ + ρ) / ρ) ≤ Real.sqrt ((v₂ + ρ) / ρ) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hvp_le hρ.le)
  have harg_ge : 1 ≤ 1 + 1 / (2 * α) * Real.sqrt ((v₁ + ρ) / ρ) := by
    have : 0 ≤ 1 / (2 * α) * Real.sqrt ((v₁ + ρ) / ρ) := by positivity
    linarith
  have harg_le : 1 + 1 / (2 * α) * Real.sqrt ((v₁ + ρ) / ρ) ≤
      1 + 1 / (2 * α) * Real.sqrt ((v₂ + ρ) / ρ) := by
    gcongr
  have hlog_nn : 0 ≤ Real.log (1 + 1 / (2 * α) * Real.sqrt ((v₁ + ρ) / ρ)) :=
    Real.log_nonneg harg_ge
  have hlog_le : Real.log (1 + 1 / (2 * α) * Real.sqrt ((v₁ + ρ) / ρ)) ≤
      Real.log (1 + 1 / (2 * α) * Real.sqrt ((v₂ + ρ) / ρ)) :=
    Real.log_le_log (by linarith) harg_le
  exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) hlog_le hlog_nn (by linarith))

/-- The clamped variance-proxy floor `max x (2 * log (2 / α) + 2)` appearing in closed-form
stitched boundaries. -/
noncomputable def closedFormQ (α x : ℝ) : ℝ :=
  max x (2 * Real.log (2 / α) + 2)

/-- Definitional expansion of `closedFormQ` as a function of `x`. -/
lemma closedFormQ_def (α : ℝ) :
    closedFormQ α = fun x ↦ max x (2 * Real.log (2 / α) + 2) := by
  rfl

/-- Pointwise evaluation of `closedFormQ`. -/
@[simp, grind =]
lemma closedFormQ_apply (α x : ℝ) :
    closedFormQ α x = max x (2 * Real.log (2 / α) + 2) := by
  rfl

/-- For `0 < α ≤ 2`, `closedFormQ α x` is at least `2`. -/
theorem two_le_closedFormQ {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) (x : ℝ) :
    2 ≤ closedFormQ α x := by
  rw [closedFormQ_apply]
  have h1 : 1 ≤ 2 / α := (one_le_div hα).mpr hα2
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg h1
  exact le_trans (by linarith) (le_max_right _ _)

/-- For `0 < α ≤ 1`, `closedFormQ α x` is nonnegative. -/
theorem closedFormQ_nonneg {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    0 ≤ closedFormQ α x :=
  (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_closedFormQ hα (hα1.trans one_le_two) x)

/-- `closedFormQ` is monotone in `x`. -/
theorem closedFormQ_mono_x (α : ℝ) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    closedFormQ α x₁ ≤ closedFormQ α x₂ :=
  max_le_max_right _ hx

/-- The closed-form stitched sub-Gaussian boundary. -/
noncomputable def closedFormSubGaussStitch (α v : ℝ) : ℝ :=
  Real.sqrt (closedFormQ α v *
    (Real.log (2 / α) + Real.log (Real.log (Real.exp 1 + closedFormQ α v))))

/-- Definitional expansion of `closedFormSubGaussStitch` as a function of `v`. -/
lemma closedFormSubGaussStitch_def (α : ℝ) :
    closedFormSubGaussStitch α = fun v ↦ Real.sqrt (closedFormQ α v *
      (Real.log (2 / α) + Real.log (Real.log (Real.exp 1 + closedFormQ α v)))) := by
  rfl

/-- Pointwise evaluation of `closedFormSubGaussStitch`. -/
@[simp, grind =]
lemma closedFormSubGaussStitch_apply (α v : ℝ) :
    closedFormSubGaussStitch α v = Real.sqrt (closedFormQ α v *
      (Real.log (2 / α) + Real.log (Real.log (Real.exp 1 + closedFormQ α v)))) := by
  rfl

/-- `closedFormSubGaussStitch` is everywhere nonnegative. -/
theorem closedFormSubGaussStitch_nonneg (α v : ℝ) : 0 ≤ closedFormSubGaussStitch α v :=
  Real.sqrt_nonneg _

/-- `closedFormSubGaussStitch` is monotone in `v` for `0 < α ≤ 1`. -/
theorem closedFormSubGaussStitch_mono_v {α v₁ v₂ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hv : v₁ ≤ v₂) :
    closedFormSubGaussStitch α v₁ ≤ closedFormSubGaussStitch α v₂ := by
  simp only [closedFormSubGaussStitch_apply]
  have hq1 : 2 ≤ closedFormQ α v₁ := two_le_closedFormQ hα (hα1.trans one_le_two) v₁
  have hq_le : closedFormQ α v₁ ≤ closedFormQ α v₂ := closedFormQ_mono_x α hv
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog1 : 1 < Real.log (Real.exp 1 + closedFormQ α v₁) := by
    conv_lhs => rw [← Real.log_exp 1]
    exact Real.log_lt_log hexp_pos (by linarith)
  have hlog2_nn : 0 ≤ Real.log (Real.log (Real.exp 1 + closedFormQ α v₁)) :=
    Real.log_nonneg hlog1.le
  have hlogα_nn : 0 ≤ Real.log (2 / α) :=
    Real.log_nonneg ((one_le_div hα).mpr (hα1.trans one_le_two))
  have hlog_le : Real.log (Real.log (Real.exp 1 + closedFormQ α v₁)) ≤
      Real.log (Real.log (Real.exp 1 + closedFormQ α v₂)) := by
    refine Real.log_le_log (zero_lt_one.trans hlog1) ?_
    exact Real.log_le_log (by linarith) (by linarith)
  refine Real.sqrt_le_sqrt (mul_le_mul hq_le (by gcongr)
    (add_nonneg hlogα_nn hlog2_nn) (by linarith))

/-- The closed-form stitched sub-gamma boundary with scale parameter `c`. -/
noncomputable def closedFormSubGammaStitch (α v c : ℝ) : ℝ :=
  4 * closedFormSubGaussStitch α v + 2 * Real.sqrt (Real.exp 1) * c *
    (Real.log (Real.pi ^ 2 / (6 * α)) + 2 * Real.log (2 + 2 * max (Real.log (2 * c)) 0))

/-- Definitional expansion of `closedFormSubGammaStitch` as a function of `c`. -/
lemma closedFormSubGammaStitch_def (α v : ℝ) :
    closedFormSubGammaStitch α v = fun c ↦ 4 * closedFormSubGaussStitch α v +
      2 * Real.sqrt (Real.exp 1) * c *
        (Real.log (Real.pi ^ 2 / (6 * α)) + 2 * Real.log (2 + 2 * max (Real.log (2 * c)) 0)) := by
  rfl

/-- Pointwise evaluation of `closedFormSubGammaStitch`. -/
@[simp, grind =]
lemma closedFormSubGammaStitch_apply (α v c : ℝ) :
    closedFormSubGammaStitch α v c = 4 * closedFormSubGaussStitch α v +
      2 * Real.sqrt (Real.exp 1) * c *
        (Real.log (Real.pi ^ 2 / (6 * α)) + 2 * Real.log (2 + 2 * max (Real.log (2 * c)) 0)) := by
  rfl

/-- For `0 ≤ c` and `0 < α ≤ 1`, `closedFormSubGammaStitch α v c` is nonnegative. -/
theorem closedFormSubGammaStitch_nonneg {α v c : ℝ} (hc : 0 ≤ c) (hα : 0 < α) (hα1 : α ≤ 1) :
    0 ≤ closedFormSubGammaStitch α v c := by
  rw [closedFormSubGammaStitch_apply]
  have h1 : 0 ≤ closedFormSubGaussStitch α v := closedFormSubGaussStitch_nonneg α v
  have hpi : 1 ≤ Real.pi ^ 2 / (6 * α) := by
    rw [one_le_div (by positivity)]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hlog1 : 0 ≤ Real.log (Real.pi ^ 2 / (6 * α)) := Real.log_nonneg hpi
  have hlog2 : 0 ≤ Real.log (2 + 2 * max (Real.log (2 * c)) 0) :=
    Real.log_nonneg (by linarith [le_max_right (Real.log (2 * c)) 0])
  positivity

/-- `closedFormSubGammaStitch` is monotone in `v` for `0 < α ≤ 1`. -/
theorem closedFormSubGammaStitch_mono_v {α v₁ v₂ c : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hv : v₁ ≤ v₂) :
    closedFormSubGammaStitch α v₁ c ≤ closedFormSubGammaStitch α v₂ c := by
  simp only [closedFormSubGammaStitch_apply, add_le_add_iff_right]
  exact mul_le_mul_of_nonneg_left (closedFormSubGaussStitch_mono_v hα hα1 hv) (by norm_num)

end ClosedFormEnvelopes

/-! ### Gamma-exponential mixture closed-form helpers -/

section GammaExponentialHelpers

/-- Effective shape parameter `1 + (v + max (ρ - c ^ 2) 0) / (c ^ 2 * b ^ 2)` in the
gamma-exponential mixture bound. -/
noncomputable def geA (c ρ v b : ℝ) : ℝ :=
  1 + (v + max (ρ - c ^ 2) 0) / (c ^ 2 * b ^ 2)

/-- Definitional expansion of `geA` as a function of `b`. -/
lemma geA_def (c ρ v : ℝ) :
    geA c ρ v = fun b ↦ 1 + (v + max (ρ - c ^ 2) 0) / (c ^ 2 * b ^ 2) := by
  rfl

/-- Pointwise evaluation of `geA`. -/
@[simp, grind =]
lemma geA_apply (c ρ v b : ℝ) :
    geA c ρ v b = 1 + (v + max (ρ - c ^ 2) 0) / (c ^ 2 * b ^ 2) := by
  rfl

/-- For `0 ≤ v`, `geA c ρ v b` is at least `1`. -/
theorem geA_ge_one {c ρ v b : ℝ} (hv : 0 ≤ v) : 1 ≤ geA c ρ v b := by
  rw [geA_apply]
  have hnum : 0 ≤ v + max (ρ - c ^ 2) 0 := add_nonneg hv (le_max_right _ _)
  have hden : 0 ≤ c ^ 2 * b ^ 2 := mul_nonneg (sq_nonneg c) (sq_nonneg b)
  linarith [div_nonneg hnum hden]

/-- For `0 ≤ v`, `geA c ρ v b` is strictly positive. -/
theorem geA_pos {c ρ v b : ℝ} (hv : 0 ≤ v) : 0 < geA c ρ v b :=
  zero_lt_one.trans_le (geA_ge_one hv)

/-- Stirling-ratio factor `a ^ a * exp (-a) / Γ(a)`. -/
noncomputable def geQ (a : ℝ) : ℝ :=
  a ^ a * Real.exp (-a) / Real.Gamma a

/-- Definitional expansion of `geQ`. -/
lemma geQ_def : geQ = fun a ↦ a ^ a * Real.exp (-a) / Real.Gamma a := by
  rfl

/-- Pointwise evaluation of `geQ`. -/
@[simp, grind =]
lemma geQ_apply (a : ℝ) : geQ a = a ^ a * Real.exp (-a) / Real.Gamma a := by
  rfl

/-- `geQ a` is strictly positive whenever `0 < a`. -/
theorem geQ_pos {a : ℝ} (ha : 0 < a) : 0 < geQ a := by
  rw [geQ_apply]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos ha a) (Real.exp_pos (-a)))
    (Real.Gamma_pos_of_pos ha)

/-- Normalization constant `r ^ r * exp (-r) / (Γ(r) * P(r, r))` with `r = ρ / c ^ 2` in the
gamma-exponential mixture bound. -/
noncomputable def geKappa (c ρ : ℝ) : ℝ :=
  let r := ρ / c ^ 2
  r ^ r * Real.exp (-r) / (Real.Gamma r * TauCeti.regularizedGamma r r)

/-- Definitional expansion of `geKappa` as a function of `ρ`. -/
lemma geKappa_def (c : ℝ) :
    geKappa c = fun ρ ↦
      let r := ρ / c ^ 2
      r ^ r * Real.exp (-r) / (Real.Gamma r * TauCeti.regularizedGamma r r) := by
  rfl

/-- Pointwise evaluation of `geKappa`. -/
@[simp, grind =]
lemma geKappa_apply (c ρ : ℝ) :
    geKappa c ρ =
      let r := ρ / c ^ 2
      r ^ r * Real.exp (-r) / (Real.Gamma r * TauCeti.regularizedGamma r r) := by
  rfl

/-- `geKappa c ρ` is strictly positive whenever `c ≠ 0` and `0 < ρ`. -/
theorem geKappa_pos {c ρ : ℝ} (hc : c ≠ 0) (hρ : 0 < ρ) : 0 < geKappa c ρ := by
  rw [geKappa_apply]
  dsimp only
  have hr : 0 < ρ / c ^ 2 := div_pos hρ (sq_pos_of_ne_zero hc)
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _))
    (mul_pos (Real.Gamma_pos_of_pos hr) (TauCeti.regularizedGamma_pos hr hr))

/-- Explicit gamma-exponential mixture ratio evaluated at excess level `x`. -/
noncomputable def geMixRatio (c ρ v b x : ℝ) : ℝ :=
  let r := ρ / c ^ 2
  let w := (x + c) / (c * b) + (v + max (ρ - c ^ 2) 0) / (c ^ 2 * b ^ 2)
  let a := geA c ρ v b
  r ^ r * Real.exp (w - r) * Real.Gamma a /
    (b * Real.Gamma r * TauCeti.regularizedGamma r r * w ^ a) * TauCeti.regularizedGamma a w

/-- Definitional expansion of `geMixRatio` as a function of `x`. -/
lemma geMixRatio_def (c ρ v b : ℝ) :
    geMixRatio c ρ v b = fun x ↦
      let r := ρ / c ^ 2
      let w := (x + c) / (c * b) + (v + max (ρ - c ^ 2) 0) / (c ^ 2 * b ^ 2)
      let a := geA c ρ v b
      r ^ r * Real.exp (w - r) * Real.Gamma a /
        (b * Real.Gamma r * TauCeti.regularizedGamma r r * w ^ a) *
          TauCeti.regularizedGamma a w := by
  rfl

/-- Pointwise evaluation of `geMixRatio`. -/
@[simp, grind =]
lemma geMixRatio_apply (c ρ v b x : ℝ) :
    geMixRatio c ρ v b x =
      let r := ρ / c ^ 2
      let w := (x + c) / (c * b) + (v + max (ρ - c ^ 2) 0) / (c ^ 2 * b ^ 2)
      let a := geA c ρ v b
      r ^ r * Real.exp (w - r) * Real.Gamma a /
        (b * Real.Gamma r * TauCeti.regularizedGamma r r * w ^ a) *
          TauCeti.regularizedGamma a w := by
  rfl

/-- `geMixRatio` is nonnegative for `0 < c`, `0 ≤ ρ`, `0 ≤ v`, `0 ≤ b`, and `-c ≤ x`. -/
theorem geMixRatio_nonneg {c ρ v b x : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hx : -c ≤ x) :
    0 ≤ geMixRatio c ρ v b x := by
  rw [geMixRatio_apply]
  dsimp only
  have hr : 0 ≤ ρ / c ^ 2 := div_nonneg hρ (sq_nonneg c)
  have hw : 0 ≤ (x + c) / (c * b) + (v + max (ρ - c ^ 2) 0) / (c ^ 2 * b ^ 2) :=
    add_nonneg (div_nonneg (by linarith) (mul_nonneg hc.le hb))
      (div_nonneg (add_nonneg hv (le_max_right _ _)) (mul_nonneg (sq_nonneg c) (sq_nonneg b)))
  have ha : 0 < geA c ρ v b := geA_pos hv
  refine mul_nonneg (div_nonneg ?_ ?_) (TauCeti.regularizedGamma_nonneg _ _)
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hr _) (Real.exp_pos _).le)
      (Real.Gamma_pos_of_pos ha).le
  · exact mul_nonneg (mul_nonneg (mul_nonneg hb (Real.Gamma_nonneg_of_nonneg hr))
      (TauCeti.regularizedGamma_nonneg _ _)) (Real.rpow_nonneg hw _)

/-- Preliminary logarithmic level `geL0` in the gamma-exponential explicit upper bound. -/
noncomputable def geL0 (c ρ α v b : ℝ) : ℝ :=
  max (Real.log (b * geQ (geA c ρ v b) / (α * geKappa c ρ))) 0

/-- Definitional expansion of `geL0` as a function of `b`. -/
lemma geL0_def (c ρ α v : ℝ) :
    geL0 c ρ α v = fun b ↦ max (Real.log (b * geQ (geA c ρ v b) / (α * geKappa c ρ))) 0 := by
  rfl

/-- Pointwise evaluation of `geL0`. -/
@[simp, grind =]
lemma geL0_apply (c ρ α v b : ℝ) :
    geL0 c ρ α v b = max (Real.log (b * geQ (geA c ρ v b) / (α * geKappa c ρ))) 0 := by
  rfl

/-- `geL0` is everywhere nonnegative. -/
theorem geL0_nonneg (c ρ α v b : ℝ) : 0 ≤ geL0 c ρ α v b :=
  le_max_right _ 0

/-- Refined logarithmic level `geL` in the gamma-exponential explicit upper bound. -/
noncomputable def geL (c ρ α v b : ℝ) : ℝ :=
  let a := geA c ρ v b
  let l0 := geL0 c ρ α v b
  max (Real.log (geQ a * (b / (α * geKappa c ρ) +
    1 / (1 + Real.sqrt (2 * a * l0) + 2 / 3 * l0)))) 0

/-- Definitional expansion of `geL` as a function of `b`. -/
lemma geL_def (c ρ α v : ℝ) :
    geL c ρ α v = fun b ↦
      let a := geA c ρ v b
      let l0 := geL0 c ρ α v b
      max (Real.log (geQ a * (b / (α * geKappa c ρ) +
        1 / (1 + Real.sqrt (2 * a * l0) + 2 / 3 * l0)))) 0 := by
  rfl

/-- Pointwise evaluation of `geL`. -/
@[simp, grind =]
lemma geL_apply (c ρ α v b : ℝ) :
    geL c ρ α v b =
      let a := geA c ρ v b
      let l0 := geL0 c ρ α v b
      max (Real.log (geQ a * (b / (α * geKappa c ρ) +
        1 / (1 + Real.sqrt (2 * a * l0) + 2 / 3 * l0)))) 0 := by
  rfl

/-- `geL` is everywhere nonnegative. -/
theorem geL_nonneg (c ρ α v b : ℝ) : 0 ≤ geL c ρ α v b :=
  le_max_right _ 0

/-- `geL0 ≤ geL` whenever `c ≠ 0`, `0 < ρ`, `0 < α`, `0 ≤ v`, and `0 ≤ b`. -/
theorem geL0_le_geL {c ρ α v b : ℝ} (hc : c ≠ 0) (hρ : 0 < ρ) (hα : 0 < α) (hv : 0 ≤ v)
    (hb : 0 ≤ b) :
    geL0 c ρ α v b ≤ geL c ρ α v b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [geL0_apply]
  · rw [geL0_apply, geL_apply]
    dsimp only
    have ha : 0 < geA c ρ v b := geA_pos hv
    have hq : 0 < geQ (geA c ρ v b) := geQ_pos ha
    have hk : 0 < geKappa c ρ := geKappa_pos hc hρ
    have h1 : 0 < b * geQ (geA c ρ v b) / (α * geKappa c ρ) := by positivity
    have hl0 : 0 ≤ geL0 c ρ α v b := geL0_nonneg c ρ α v b
    have hden : 0 < 1 + Real.sqrt (2 * geA c ρ v b * geL0 c ρ α v b) +
        2 / 3 * geL0 c ρ α v b := by positivity
    have hadd : 0 < geQ (geA c ρ v b) /
        (1 + Real.sqrt (2 * geA c ρ v b * geL0 c ρ α v b) + 2 / 3 * geL0 c ρ α v b) :=
      div_pos hq hden
    have heq : geQ (geA c ρ v b) * (b / (α * geKappa c ρ) +
        1 / (1 + Real.sqrt (2 * geA c ρ v b * geL0 c ρ α v b) + 2 / 3 * geL0 c ρ α v b)) =
        b * geQ (geA c ρ v b) / (α * geKappa c ρ) +
        geQ (geA c ρ v b) /
          (1 + Real.sqrt (2 * geA c ρ v b * geL0 c ρ α v b) + 2 / 3 * geL0 c ρ α v b) := by
      ring
    rw [heq]
    exact max_le_max_right 0 (Real.log_le_log h1 (by linarith))

/-- Auxiliary inverse-tail function `geD a L` in the gamma-exponential upper bound. -/
noncomputable def geD (a L : ℝ) : ℝ :=
  if L ≤ 0 ∨ a ≤ 0 then 0 else
    min (Real.sqrt (2 * a * L) + L)
      (Real.sqrt (2 * a * L) + 2 * L / 3 +
        (1 + a / (Real.sqrt (2 * a * L) + 2 * L / 3)) *
          (L / 3 - Real.sqrt (2 * a * L) +
            a * Real.log (1 + Real.sqrt (2 * L / a) + 2 * L / (3 * a))))

/-- Definitional expansion of `geD` as a function of `L`. -/
lemma geD_def (a : ℝ) :
    geD a = fun L ↦ if L ≤ 0 ∨ a ≤ 0 then 0 else
      min (Real.sqrt (2 * a * L) + L)
        (Real.sqrt (2 * a * L) + 2 * L / 3 +
          (1 + a / (Real.sqrt (2 * a * L) + 2 * L / 3)) *
            (L / 3 - Real.sqrt (2 * a * L) +
              a * Real.log (1 + Real.sqrt (2 * L / a) + 2 * L / (3 * a)))) := by
  rfl

/-- Pointwise evaluation of `geD`. -/
@[simp, grind =]
lemma geD_apply (a L : ℝ) :
    geD a L = if L ≤ 0 ∨ a ≤ 0 then 0 else
      min (Real.sqrt (2 * a * L) + L)
        (Real.sqrt (2 * a * L) + 2 * L / 3 +
          (1 + a / (Real.sqrt (2 * a * L) + 2 * L / 3)) *
            (L / 3 - Real.sqrt (2 * a * L) +
              a * Real.log (1 + Real.sqrt (2 * L / a) + 2 * L / (3 * a)))) := by
  rfl

/-- At `L = 0`, `geD a 0 = 0`. -/
lemma geD_zero_right (a : ℝ) : geD a 0 = 0 := by
  simp

private lemma geD_aux_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u ^ 2 / 6 - u + Real.log (1 + u + u ^ 2 / 3) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 6 - x + Real.log (1 + x + x ^ 2 / 3)
  let f' : ℝ → ℝ := fun x ↦ x ^ 3 / (9 * (1 + x + x ^ 2 / 3))
  have hpoly_pos : ∀ x : ℝ, 0 ≤ x → 0 < 1 + x + x ^ 2 / 3 := fun x hx ↦ by positivity
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' x) x := fun x hx ↦ by
    have hp : 0 < 1 + x + x ^ 2 / 3 := hpoly_pos x hx
    have hpoly : HasDerivAt (fun t ↦ 1 + t + t ^ 2 / 3) (1 + 2 * x / 3) x := by
      have h1 : HasDerivAt (fun t ↦ (1 : ℝ) + t) 1 x := (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun t ↦ t ^ 2 / 3) (2 * x / 3) x := by
        simpa [Nat.cast_ofNat] using (hasDerivAt_pow 2 x).div_const (3 : ℝ)
      exact h1.add h2
    have hlog : HasDerivAt (fun t ↦ Real.log (1 + t + t ^ 2 / 3))
        ((1 + 2 * x / 3) / (1 + x + x ^ 2 / 3)) x := by
      refine ((Real.hasDerivAt_log hp.ne').comp x hpoly).congr_deriv ?_
      rw [div_eq_mul_inv]
      ring
    have hquad : HasDerivAt (fun t ↦ t ^ 2 / 6 - t) (x / 3 - 1) x := by
      have hsq : HasDerivAt (fun t ↦ t ^ 2 / 6) (x / 3) x := by
        refine ((hasDerivAt_pow 2 x).div_const (6 : ℝ)).congr_deriv ?_
        simp only [Nat.cast_ofNat]
        ring
      exact hsq.sub (hasDerivAt_id x)
    refine (hquad.add hlog).congr_deriv ?_
    dsimp only [f']
    have hx' : (0 : ℝ) ≤ x := hx
    have hmul : (x / 3 - 1 + (1 + 2 * x / 3) / (1 + x + x ^ 2 / 3)) *
        (9 * (1 + x + x ^ 2 / 3)) =
        (x / 3 - 1) * (9 * (1 + x + x ^ 2 / 3)) +
          9 * ((1 + 2 * x / 3) / (1 + x + x ^ 2 / 3) * (1 + x + x ^ 2 / 3)) := by ring
    rw [eq_div_iff (by positivity), hmul, div_mul_cancel₀ _ hp.ne']
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
      fun x hx ↦ ?_
    have hx' : 0 ≤ x := (interior_subset hx : (0 : ℝ) ≤ x)
    have hp : 0 < 1 + x + x ^ 2 / 3 := hpoly_pos x hx'
    dsimp only [f']
    positivity
  have hf0 : f 0 = 0 := by simp [f]
  exact hf0 ▸ hmono (Set.mem_Ici.mpr le_rfl) hu hu

/-- `geD a L` is everywhere nonnegative. -/
theorem geD_nonneg (a L : ℝ) : 0 ≤ geD a L := by
  rw [geD_apply]
  split_ifs with h
  · exact le_rfl
  · push Not at h
    rcases h with ⟨hL, ha⟩
    have hbranch1 : 0 ≤ Real.sqrt (2 * a * L) + L := by positivity
    let u : ℝ := Real.sqrt (2 * L / a)
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hu_sq : u ^ 2 = 2 * L / a := Real.sq_sqrt (by positivity)
    have hL_eq : L = a * u ^ 2 / 2 := by
      rw [hu_sq]
      field_simp [ha.ne']
    have hsqrt_eq : Real.sqrt (2 * a * L) = a * u := by
      symm
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, hu_sq]
      field_simp [ha.ne']
    have haux : 0 ≤ L / 3 - Real.sqrt (2 * a * L) +
        a * Real.log (1 + Real.sqrt (2 * L / a) + 2 * L / (3 * a)) := by
      have hident : L / 3 - Real.sqrt (2 * a * L) +
          a * Real.log (1 + Real.sqrt (2 * L / a) + 2 * L / (3 * a)) =
          a * (u ^ 2 / 6 - u + Real.log (1 + u + u ^ 2 / 3)) := by
        have h2L : 2 * L / (3 * a) = u ^ 2 / 3 := by
          rw [hL_eq]
          field_simp [ha.ne']
        change L / 3 - Real.sqrt (2 * a * L) +
          a * Real.log (1 + u + 2 * L / (3 * a)) = _
        rw [h2L, hsqrt_eq, hL_eq]
        ring
      rw [hident]
      exact mul_nonneg ha.le (geD_aux_nonneg hu_nn)
    have hbranch2 : 0 ≤ Real.sqrt (2 * a * L) + 2 * L / 3 +
        (1 + a / (Real.sqrt (2 * a * L) + 2 * L / 3)) *
          (L / 3 - Real.sqrt (2 * a * L) +
            a * Real.log (1 + Real.sqrt (2 * L / a) + 2 * L / (3 * a))) := by
      have h1 : 0 ≤ Real.sqrt (2 * a * L) + 2 * L / 3 := by positivity
      have h2 : 0 ≤ 1 + a / (Real.sqrt (2 * a * L) + 2 * L / 3) := by positivity
      exact add_nonneg h1 (mul_nonneg h2 haux)
    exact le_min hbranch1 hbranch2

/-- Explicit gamma-exponential upper boundary `c * (b - 1) + c * b * geD (geA c ρ v b) ...`. -/
noncomputable def geExplicitUpper (c ρ α v b : ℝ) : ℝ :=
  c * (b - 1) + c * b * geD (geA c ρ v b) (geL c ρ α v b)

/-- Definitional expansion of `geExplicitUpper` as a function of `b`. -/
lemma geExplicitUpper_def (c ρ α v : ℝ) :
    geExplicitUpper c ρ α v = fun b ↦
      c * (b - 1) + c * b * geD (geA c ρ v b) (geL c ρ α v b) := by
  rfl

/-- Pointwise evaluation of `geExplicitUpper`. -/
@[simp, grind =]
lemma geExplicitUpper_apply (c ρ α v b : ℝ) :
    geExplicitUpper c ρ α v b =
      c * (b - 1) + c * b * geD (geA c ρ v b) (geL c ρ α v b) := by
  rfl

/-- For `0 ≤ c` and `0 ≤ b`, `geExplicitUpper c ρ α v b` is at least `c * (b - 1)`. -/
theorem geExplicitUpper_ge {c ρ α v b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) :
    c * (b - 1) ≤ geExplicitUpper c ρ α v b := by
  rw [geExplicitUpper_apply]
  linarith [mul_nonneg (mul_nonneg hc hb) (geD_nonneg (geA c ρ v b) (geL c ρ α v b))]

end GammaExponentialHelpers

/-! ### Deterministic and probabilistic recursive envelope induction -/

section RecursiveEnvelope

/-- **Deterministic recursive envelope induction**: if `Z` satisfies `Z 0 ≤ R 0` and the recursive
bound `Z (t - 1) ≤ R (t - 1) → Z t ≤ a t * Z (t - 1) + b t + vXi t`, where `A` accumulates
positive multipliers `a s`, `R t = A t * (R 0 + ∑ s ∈ Ico 1 (t + 1), b s / A s + U t)` for
`t ≥ 1`, `M t` dominates `∑ s ∈ Ico 1 (t + 1), vXi s / A s`, and `M t ≤ U t` holds on any minimal
crossing `t` (`(∀ s < t, Z s ≤ R s) → R t < Z t`), then `Z t ≤ R t` for all `t : ℕ`. -/
theorem forall_le_of_recursive_envelope {Z R b vXi U M a A : ℕ → ℝ}
    (ha_pos : ∀ s ≥ 1, 0 < a s)
    (hA0 : A 0 = 1) (hA_succ : ∀ s, A (s + 1) = A s * a (s + 1))
    (hR_eq : ∀ t ≥ 1, R t = A t * (R 0 + ∑ s ∈ Finset.Ico 1 (t + 1), b s / A s + U t))
    (hZ0 : Z 0 ≤ R 0)
    (hZ_step : ∀ t ≥ 1, Z (t - 1) ≤ R (t - 1) → Z t ≤ a t * Z (t - 1) + b t + vXi t)
    (hM_ge : ∀ t ≥ 1, (∑ s ∈ Finset.Ico 1 (t + 1), vXi s / A s) ≤ M t)
    (hcross : ∀ t ≥ 1, (∀ s < t, Z s ≤ R s) → R t < Z t → M t ≤ U t) :
    ∀ t : ℕ, Z t ≤ R t := by
  by_contra! hex
  let τ : ℕ := Nat.find hex
  have hτ_lt : R τ < Z τ := Nat.find_spec hex
  have hτ_min : ∀ s < τ, Z s ≤ R s := fun s hs ↦ not_lt.mp (Nat.find_min hex hs)
  have hτ_pos : 1 ≤ τ := by
    by_contra! hτ0
    have h0 : τ = 0 := by omega
    rw [h0] at hτ_lt
    exact hτ_lt.not_ge hZ0
  have hA_pos : ∀ s : ℕ, 0 < A s := fun s ↦ by
    induction s with
    | zero => rw [hA0]; exact zero_lt_one
    | succ s ih => rw [hA_succ s]; exact mul_pos ih (ha_pos (s + 1) (by omega))
  have hstep_div : ∀ s ∈ Finset.Ico 1 (τ + 1),
      Z s / A s - Z (s - 1) / A (s - 1) ≤ b s / A s + vXi s / A s := fun s hs ↦ by
    rw [Finset.mem_Ico] at hs
    have hs1 : 1 ≤ s := hs.1
    have hsm1 : s - 1 < τ := by omega
    have hZs := hZ_step s hs1 (hτ_min (s - 1) hsm1)
    have hAs_pos : 0 < A s := hA_pos s
    have hAsm1_pos : 0 < A (s - 1) := hA_pos (s - 1)
    have has_pos : 0 < a s := ha_pos s hs1
    have hAs_eq : A s = A (s - 1) * a s := by
      have hs_eq : (s - 1) + 1 = s := by omega
      conv_lhs => rw [← hs_eq]
      rw [hA_succ (s - 1), hs_eq]
    have hdiv_eq : a s * Z (s - 1) / A s = Z (s - 1) / A (s - 1) := by
      rw [hAs_eq]
      field_simp [hAsm1_pos.ne', has_pos.ne']
    have hdiv_le : Z s / A s ≤ (a s * Z (s - 1) + b s + vXi s) / A s :=
      div_le_div_of_nonneg_right hZs hAs_pos.le
    rw [add_div, add_div, hdiv_eq] at hdiv_le
    linarith
  have hsum_le : Z τ / A τ - Z 0 / A 0 ≤
      (∑ s ∈ Finset.Ico 1 (τ + 1), b s / A s) + ∑ s ∈ Finset.Ico 1 (τ + 1), vXi s / A s := by
    have htel : ∑ s ∈ Finset.Ico 1 (τ + 1), (Z s / A s - Z (s - 1) / A (s - 1)) =
        Z τ / A τ - Z 0 / A 0 := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hshift : ∀ k : ℕ, Z (1 + k) / A (1 + k) - Z (1 + k - 1) / A (1 + k - 1) =
          Z (k + 1) / A (k + 1) - Z k / A k := fun k ↦ by
        simp only [Nat.add_sub_cancel_left]
        rw [Nat.add_comm 1 k]
      simp_rw [hshift]
      exact Finset.sum_range_sub (fun k ↦ Z k / A k) τ
    calc Z τ / A τ - Z 0 / A 0
        = ∑ s ∈ Finset.Ico 1 (τ + 1), (Z s / A s - Z (s - 1) / A (s - 1)) := htel.symm
      _ ≤ ∑ s ∈ Finset.Ico 1 (τ + 1), (b s / A s + vXi s / A s) :=
          Finset.sum_le_sum hstep_div
      _ = (∑ s ∈ Finset.Ico 1 (τ + 1), b s / A s) + ∑ s ∈ Finset.Ico 1 (τ + 1), vXi s / A s :=
          Finset.sum_add_distrib
  have hZ0_div : Z 0 / A 0 ≤ R 0 := by simpa [hA0] using hZ0
  have hMU : M τ ≤ U τ := hcross τ hτ_pos hτ_min hτ_lt
  have hM_le : ∑ s ∈ Finset.Ico 1 (τ + 1), vXi s / A s ≤ M τ := hM_ge τ hτ_pos
  have hdiv_tau : Z τ / A τ ≤ R 0 + ∑ s ∈ Finset.Ico 1 (τ + 1), b s / A s + U τ := by linarith
  have hAτ_pos : 0 < A τ := hA_pos τ
  have hle_R : Z τ ≤ R τ := by
    rw [hR_eq τ hτ_pos]
    exact (div_le_iff₀' hAτ_pos).mp hdiv_tau
  exact hτ_lt.not_ge hle_R

/-- **Probabilistic recursive envelope inequality** (`ℝ≥0∞`-valued measure): if the initial event
`{ω | R 0 ω < Z 0 ω}` has measure at most `α₀`, the innovation-envelope crossing event
`{ω | ∃ t ≥ 1, M t ω < Y t ω}` has measure at most `α`, and the recursive envelope hypotheses hold
almost surely (with `Y t` dominating `∑ s ∈ Ico 1 (t + 1), vXi s / A s`), then
`P {ω | ∃ t, R t ω < Z t ω} ≤ α₀ + α`. -/
theorem measure_exists_gt_recursive_envelope_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z R b vXi U M Y a A : ℕ → Ω → ℝ} {α₀ α : ℝ≥0∞}
    (h0 : P {ω | R 0 ω < Z 0 ω} ≤ α₀)
    (h1 : P {ω | ∃ t ≥ 1, M t ω < Y t ω} ≤ α)
    (ha_pos : ∀ᵐ ω ∂P, ∀ s ≥ 1, 0 < a s ω)
    (hA0 : ∀ᵐ ω ∂P, A 0 ω = 1)
    (hA_succ : ∀ᵐ ω ∂P, ∀ s, A (s + 1) ω = A s ω * a (s + 1) ω)
    (hR_eq : ∀ᵐ ω ∂P, ∀ t ≥ 1,
      R t ω = A t ω * (R 0 ω + ∑ s ∈ Finset.Ico 1 (t + 1), b s ω / A s ω + U t ω))
    (hZ_step : ∀ᵐ ω ∂P, ∀ t ≥ 1,
      Z (t - 1) ω ≤ R (t - 1) ω → Z t ω ≤ a t ω * Z (t - 1) ω + b t ω + vXi t ω)
    (hY_ge : ∀ᵐ ω ∂P, ∀ t ≥ 1, (∑ s ∈ Finset.Ico 1 (t + 1), vXi s ω / A s ω) ≤ Y t ω)
    (hcross : ∀ᵐ ω ∂P, ∀ t ≥ 1, (∀ s < t, Z s ω ≤ R s ω) → R t ω < Z t ω → M t ω ≤ U t ω) :
    P {ω | ∃ t : ℕ, R t ω < Z t ω} ≤ α₀ + α := by
  let E₀ : Set Ω := {ω | R 0 ω < Z 0 ω}
  let E₁ : Set Ω := {ω | ∃ t ≥ 1, M t ω < Y t ω}
  let N : Set Ω := {ω | ¬ (
    (∀ s ≥ 1, 0 < a s ω) ∧
    A 0 ω = 1 ∧
    (∀ s, A (s + 1) ω = A s ω * a (s + 1) ω) ∧
    (∀ t ≥ 1, R t ω = A t ω * (R 0 ω + ∑ s ∈ Finset.Ico 1 (t + 1), b s ω / A s ω + U t ω)) ∧
    (∀ t ≥ 1, Z (t - 1) ω ≤ R (t - 1) ω → Z t ω ≤ a t ω * Z (t - 1) ω + b t ω + vXi t ω) ∧
    (∀ t ≥ 1, (∑ s ∈ Finset.Ico 1 (t + 1), vXi s ω / A s ω) ≤ Y t ω) ∧
    (∀ t ≥ 1, (∀ s < t, Z s ω ≤ R s ω) → R t ω < Z t ω → M t ω ≤ U t ω))}
  have hN_zero : P N = 0 := by
    rw [ae_iff] at ha_pos hA0 hA_succ hR_eq hZ_step hY_ge hcross
    have hsub : N ⊆ {ω | ¬ ∀ s ≥ 1, 0 < a s ω} ∪
        ({ω | ¬ A 0 ω = 1} ∪
        ({ω | ¬ ∀ s, A (s + 1) ω = A s ω * a (s + 1) ω} ∪
        ({ω | ¬ ∀ t ≥ 1, R t ω =
          A t ω * (R 0 ω + ∑ s ∈ Finset.Ico 1 (t + 1), b s ω / A s ω + U t ω)} ∪
        ({ω | ¬ ∀ t ≥ 1,
          Z (t - 1) ω ≤ R (t - 1) ω → Z t ω ≤ a t ω * Z (t - 1) ω + b t ω + vXi t ω} ∪
        ({ω | ¬ ∀ t ≥ 1, (∑ s ∈ Finset.Ico 1 (t + 1), vXi s ω / A s ω) ≤ Y t ω} ∪
          {ω | ¬ ∀ t ≥ 1, (∀ s < t, Z s ω ≤ R s ω) → R t ω < Z t ω → M t ω ≤ U t ω}))))) := by
      intro ω hω
      simp only [N, Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      tauto
    refine measure_mono_null hsub ?_
    simp only [measure_union_null_iff]
    exact ⟨ha_pos, hA0, hA_succ, hR_eq, hZ_step, hY_ge, hcross⟩
  have hsub_all : {ω | ∃ t : ℕ, R t ω < Z t ω} ⊆ (E₀ ∪ E₁) ∪ N := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hE0, hE1⟩, hN⟩
    dsimp only [N] at hN
    rw [Set.mem_ofPred_eq, not_not] at hN
    simp only [E₀, E₁, Set.mem_ofPred_eq, not_lt, not_exists, not_and] at hE0 hE1
    rcases hN with ⟨haω, hA0ω, hAsω, hRω, hZω, hYω, hcω⟩
    have hall : ∀ t : ℕ, Z t ω ≤ R t ω :=
      forall_le_of_recursive_envelope haω hA0ω hAsω hRω hE0 hZω
        (fun t ht ↦ (hYω t ht).trans (hE1 t ht)) hcω
    rcases hω with ⟨t, ht⟩
    exact ht.not_ge (hall t)
  calc P {ω | ∃ t : ℕ, R t ω < Z t ω}
      ≤ P ((E₀ ∪ E₁) ∪ N) := measure_mono hsub_all
    _ ≤ P (E₀ ∪ E₁) + P N := measure_union_le _ _
    _ = P (E₀ ∪ E₁) := by rw [hN_zero, add_zero]
    _ ≤ P E₀ + P E₁ := measure_union_le _ _
    _ ≤ α₀ + α := add_le_add h0 h1

/-- Real-valued version of `measure_exists_gt_recursive_envelope_le` on a finite measure space. -/
theorem measureReal_exists_gt_recursive_envelope_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {Z R b vXi U M Y a A : ℕ → Ω → ℝ} {α₀ α : ℝ}
    (h0 : P.real {ω | R 0 ω < Z 0 ω} ≤ α₀)
    (h1 : P.real {ω | ∃ t ≥ 1, M t ω < Y t ω} ≤ α)
    (ha_pos : ∀ᵐ ω ∂P, ∀ s ≥ 1, 0 < a s ω)
    (hA0 : ∀ᵐ ω ∂P, A 0 ω = 1)
    (hA_succ : ∀ᵐ ω ∂P, ∀ s, A (s + 1) ω = A s ω * a (s + 1) ω)
    (hR_eq : ∀ᵐ ω ∂P, ∀ t ≥ 1,
      R t ω = A t ω * (R 0 ω + ∑ s ∈ Finset.Ico 1 (t + 1), b s ω / A s ω + U t ω))
    (hZ_step : ∀ᵐ ω ∂P, ∀ t ≥ 1,
      Z (t - 1) ω ≤ R (t - 1) ω → Z t ω ≤ a t ω * Z (t - 1) ω + b t ω + vXi t ω)
    (hY_ge : ∀ᵐ ω ∂P, ∀ t ≥ 1, (∑ s ∈ Finset.Ico 1 (t + 1), vXi s ω / A s ω) ≤ Y t ω)
    (hcross : ∀ᵐ ω ∂P, ∀ t ≥ 1, (∀ s < t, Z s ω ≤ R s ω) → R t ω < Z t ω → M t ω ≤ U t ω) :
    P.real {ω | ∃ t : ℕ, R t ω < Z t ω} ≤ α₀ + α := by
  have hα₀ : 0 ≤ α₀ := measureReal_nonneg.trans h0
  have hα : 0 ≤ α := measureReal_nonneg.trans h1
  have h0' : P {ω | R 0 ω < Z 0 ω} ≤ ENNReal.ofReal α₀ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | R 0 ω < Z 0 ω}), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal h0
  have h1' : P {ω | ∃ t ≥ 1, M t ω < Y t ω} ≤ ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | ∃ t ≥ 1, M t ω < Y t ω}),
      ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal h1
  have hP := measure_exists_gt_recursive_envelope_le h0' h1'
    ha_pos hA0 hA_succ hR_eq hZ_step hY_ge hcross
  rw [← ENNReal.ofReal_add hα₀ hα] at hP
  rw [measureReal_def]
  simpa only [ENNReal.toReal_ofReal (add_nonneg hα₀ hα)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hP

/-- Nontrivial varying witness demonstrating joint satisfiability of all hypotheses of
`forall_le_of_recursive_envelope`. -/
theorem exists_nontrivial_recursive_envelope :
    ∃ (Z R b vXi U M a A : ℕ → ℝ),
      Z 0 ≠ Z 1 ∧ Z 1 < R 1 ∧
      (∀ s ≥ 1, 0 < a s) ∧
      A 0 = 1 ∧ (∀ s, A (s + 1) = A s * a (s + 1)) ∧
      (∀ t ≥ 1, R t = A t * (R 0 + ∑ s ∈ Finset.Ico 1 (t + 1), b s / A s + U t)) ∧
      Z 0 ≤ R 0 ∧
      (∀ t ≥ 1, Z (t - 1) ≤ R (t - 1) → Z t ≤ a t * Z (t - 1) + b t + vXi t) ∧
      (∀ t ≥ 1, (∑ s ∈ Finset.Ico 1 (t + 1), vXi s / A s) ≤ M t) ∧
      (∀ t ≥ 1, (∀ s < t, Z s ≤ R s) → R t < Z t → M t ≤ U t) ∧
      (∀ t : ℕ, Z t ≤ R t) := by
  let a : ℕ → ℝ := fun _ ↦ 1 / 2
  let A : ℕ → ℝ := fun s ↦ (1 / 2 : ℝ) ^ s
  let b : ℕ → ℝ := fun _ ↦ 1
  let vXi : ℕ → ℝ := fun s ↦ (1 / 2 : ℝ) ^ s
  let M : ℕ → ℝ := fun t ↦ (t : ℝ)
  let U : ℕ → ℝ := fun t ↦ (t : ℝ)
  let R : ℕ → ℝ := fun t ↦ match t with
    | 0 => 1
    | t => A t * (1 + ∑ s ∈ Finset.Ico 1 (t + 1), b s / A s + U t)
  let Z : ℕ → ℝ := Nat.rec (1 / 2 : ℝ) fun t prev ↦ a (t + 1) * prev + b (t + 1) + vXi (t + 1)
  have ha_pos : ∀ s ≥ 1, 0 < a s := fun _ _ ↦ by norm_num
  have hA0 : A 0 = 1 := by simp [A]
  have hA_succ : ∀ s, A (s + 1) = A s * a (s + 1) := fun s ↦ by
    simp only [A, a, pow_succ]
  have hR_eq : ∀ t ≥ 1, R t = A t * (R 0 + ∑ s ∈ Finset.Ico 1 (t + 1), b s / A s + U t) := by
    intro t ht
    cases t with
    | zero => omega
    | succ k => simp [R]
  have hZ0 : Z 0 ≤ R 0 := by norm_num [Z, R]
  have hZ_step : ∀ t ≥ 1, Z (t - 1) ≤ R (t - 1) → Z t ≤ a t * Z (t - 1) + b t + vXi t := by
    intro t ht _
    cases t with
    | zero => omega
    | succ k => simp [Z]
  have hM_ge : ∀ t ≥ 1, (∑ s ∈ Finset.Ico 1 (t + 1), vXi s / A s) ≤ M t := by
    intro t _
    have hterm : ∀ s ∈ Finset.Ico 1 (t + 1), vXi s / A s = 1 := fun s _ ↦ by
      simp [vXi, A]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    simp [M]
  have hcross : ∀ t ≥ 1, (∀ s < t, Z s ≤ R s) → R t < Z t → M t ≤ U t :=
    fun t _ _ _ ↦ le_rfl
  have hZ1 : Z 1 = 7 / 4 := by norm_num [Z, a, b, vXi]
  have hR1 : R 1 = 2 := by norm_num [R, A, b, U]
  have hZ0_ne : Z 0 ≠ Z 1 := by rw [hZ1]; norm_num [Z]
  have hZR1 : Z 1 < R 1 := by rw [hZ1, hR1]; norm_num
  exact ⟨Z, R, b, vXi, U, M, a, A, hZ0_ne, hZR1, ha_pos, hA0, hA_succ, hR_eq, hZ0,
    hZ_step, hM_ge, hcross,
    forall_le_of_recursive_envelope ha_pos hA0 hA_succ hR_eq hZ0 hZ_step hM_ge hcross⟩

end RecursiveEnvelope

end ProbabilityTheory
