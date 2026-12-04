module

public import PaperLib.Analysis.UnboundedOperator.Friedrichs
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.NumberTheory.Harmonic.GammaDeriv

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Operator Spectral Zeta Functions, Regularized Values at One, and Rescaling Laws

For a partially defined linear operator `T : H →ₗ.[ℂ] H` on a complex Hilbert space `H`, this
module develops the canonical operator spectral zeta function `T.spectralZeta`, its regularized
value `T.regZetaOne A` at `s = 1`, the scale-homogeneous regularized invariant
`T.tildeRegZetaOne A`, homothety rescaling identities, Mellin pole-subtraction limits involving
Euler's constant, and the Laurent residue identity for Krein resolvent logarithmic derivatives.

## Main declarations

- `LinearPMap.eigenspace`, `LinearPMap.eigenMultiplicity`,
  `LinearPMap.eigenMultiplicity_eq_zero_of_neg`
- `LinearPMap.agmonPower`, `LinearPMap.agmonPower_of_pos`, `LinearPMap.agmonPower_zero`,
  `LinearPMap.agmonPower_one_of_ne_zero`, `LinearPMap.agmonPower_div_pos`
- `LinearPMap.spectralDirichletSeries`, `LinearPMap.IsSpectralZetaContinuation`,
  `LinearPMap.IsSpectralZetaContinuation.eq_of_isSpectralZetaContinuation`
- `LinearPMap.spectralZeta`, `LinearPMap.spectralDet`, `LinearPMap.HasRegZetaOne`,
  `LinearPMap.regZetaOne`, `LinearPMap.tildeRegZetaOne`,
  `LinearPMap.HasRegZetaOne.add_of_eigenMultiplicity`
- `LinearPMap.scaleInv`, `LinearPMap.spectralZeta_scaleInv`,
  `LinearPMap.HasRegZetaOne.scaleInv`, `LinearPMap.regZetaOne_scaleInv`,
  `LinearPMap.tildeRegZetaOne_scaleInv`, `LinearPMap.tendsto_spectralZeta_sub_cpow_div`,
  `LinearPMap.eigenMultiplicity_unitaryConj`, `LinearPMap.spectralZeta_unitaryConj`,
  `LinearPMap.HasRegZetaOne.unitaryConj`, `LinearPMap.regZetaOne_unitaryConj`,
  `LinearPMap.tildeRegZetaOne_unitaryConj`, `LinearPMap.eq_friedrichsExtension_of_energyCore`,
  `LinearPMap.friedrichsExtension_scaleInv`, `LinearPMap.friedrichsExtension_unitaryConj`
- `Complex.tendsto_inv_Gamma_mul_pole_sub_pole`,
  `Real.tendsto_neg_logDeriv_pole_add_const`
- `LinearPMap.hasRegZetaOne_smul_id_complex`
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped InnerProductSpace Real

namespace LinearPMap

section EigenspacesAndAgmonPower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The real-eigenvalue eigenspace `{v ∈ T.domain | T v = μ • v}` of `T : H →ₗ.[ℂ] H` as a complex
submodule of `H`. -/
def eigenspace (T : H →ₗ.[ℂ] H) (μ : ℝ) : Submodule ℂ H where
  carrier := {v : H | ∃ hv : v ∈ T.domain, T ⟨v, hv⟩ = (μ : ℂ) • v}
  zero_mem' := ⟨T.domain.zero_mem, by
    change T 0 = (μ : ℂ) • (0 : H)
    rw [map_zero, smul_zero]⟩
  add_mem' := by
    rintro x y ⟨hx, hTx⟩ ⟨hy, hTy⟩
    refine ⟨T.domain.add_mem hx hy, ?_⟩
    change T (⟨x, hx⟩ + ⟨y, hy⟩) = (μ : ℂ) • (x + y)
    rw [map_add, hTx, hTy, smul_add]
  smul_mem' := by
    rintro c x ⟨hx, hTx⟩
    refine ⟨T.domain.smul_mem c hx, ?_⟩
    change T (c • ⟨x, hx⟩) = (μ : ℂ) • (c • x)
    rw [map_smul, hTx, smul_comm]

/-- Membership characterization for `LinearPMap.eigenspace`. -/
@[simp, grind =]
theorem mem_eigenspace_iff (T : H →ₗ.[ℂ] H) (μ : ℝ) (v : H) :
    v ∈ T.eigenspace μ ↔ ∃ hv : v ∈ T.domain, T ⟨v, hv⟩ = (μ : ℂ) • v := by
  rfl

/-- Geometric multiplicity `finrank ℂ (T.eigenspace μ)` of a real scalar `μ` for `T`. -/
def eigenMultiplicity (T : H →ₗ.[ℂ] H) (μ : ℝ) : ℕ :=
  Module.finrank ℂ (T.eigenspace μ)

/-- Unfolding identity for `LinearPMap.eigenMultiplicity`. -/
theorem eigenMultiplicity_def (T : H →ₗ.[ℂ] H) (μ : ℝ) :
    T.eigenMultiplicity μ = Module.finrank ℂ (T.eigenspace μ) := by
  rfl

/-- A nonnegative operator (`HasLowerBound 0`) has zero multiplicity at every strictly negative
scalar `μ < 0`. -/
theorem eigenMultiplicity_eq_zero_of_neg {T : H →ₗ.[ℂ] H} (hT : T.HasLowerBound 0)
    {μ : ℝ} (hμ : μ < 0) : T.eigenMultiplicity μ = 0 := by
  rw [eigenMultiplicity_def]
  suffices Subsingleton (T.eigenspace μ) by exact Module.finrank_zero_of_subsingleton
  have hzero : ∀ v : H, v ∈ T.eigenspace μ → v = 0 := by
    intro v hv_mem
    rcases (mem_eigenspace_iff T μ v).mp hv_mem with ⟨hv, hTv⟩
    by_contra hv0
    have hlow := hT ⟨v, hv⟩
    rw [zero_mul] at hlow
    have hre : RCLike.re ⟪(↑(⟨v, hv⟩ : T.domain) : H), T ⟨v, hv⟩⟫_ℂ = μ * ‖v‖ ^ 2 := by
      change (⟪v, T ⟨v, hv⟩⟫_ℂ).re = μ * ‖v‖ ^ 2
      rw [hTv, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [sq, Complex.mul_re]
    have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
    have hneg : μ * ‖v‖ ^ 2 < 0 := mul_neg_of_neg_of_pos hμ hpos
    linarith
  exact Subsingleton.intro fun a b ↦ Subtype.ext ((hzero a.1 a.2).trans (hzero b.1 b.2).symm)

/-- Complex power `μ⁻ˢ` with the standard Agmon branch cut along the positive imaginary half-plane
for negative eigenvalues (`exp(-π i s) (-μ)⁻ˢ` when `μ < 0`, and `0` at `μ = 0`). -/
def agmonPower (μ : ℝ) (s : ℂ) : ℂ :=
  if 0 < μ then (μ : ℂ) ^ (-s)
  else if μ < 0 then Complex.exp (-Real.pi * Complex.I * s) * ((-μ : ℝ) : ℂ) ^ (-s)
  else 0

/-- Unfolding identity for `LinearPMap.agmonPower`. -/
theorem agmonPower_def (μ : ℝ) (s : ℂ) :
    agmonPower μ s =
      if 0 < μ then (μ : ℂ) ^ (-s)
      else if μ < 0 then Complex.exp (-Real.pi * Complex.I * s) * ((-μ : ℝ) : ℂ) ^ (-s)
      else 0 := by
  rfl

/-- Evaluation of `agmonPower` on a strictly positive eigenvalue. -/
@[simp, grind =]
theorem agmonPower_of_pos {μ : ℝ} (hμ : 0 < μ) (s : ℂ) :
    agmonPower μ s = (μ : ℂ) ^ (-s) := by
  simp [agmonPower, hμ]

/-- Evaluation of `agmonPower` at `μ = 0`. -/
@[simp, grind =]
theorem agmonPower_zero (s : ℂ) : agmonPower 0 s = 0 := by
  simp [agmonPower]

/-- At `s = 1`, `agmonPower μ 1 = μ⁻¹` for every nonzero real `μ` (both positive and negative). -/
theorem agmonPower_one_of_ne_zero {μ : ℝ} (hμ : μ ≠ 0) :
    agmonPower μ 1 = (μ : ℂ)⁻¹ := by
  rcases lt_trichotomy μ 0 with hneg | rfl | hpos
  · have hpos' : ¬ 0 < μ := not_lt.mpr hneg.le
    simp only [agmonPower, hpos', ↓reduceIte, hneg, mul_one, cpow_neg_one, ofReal_neg]
    have hexp : Complex.exp (-↑Real.pi * Complex.I) = -1 := by
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp]
    ring
  · exact (hμ rfl).elim
  · simp [agmonPower, hpos, cpow_neg_one]

private theorem ofReal_pos_cpow_div {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (s : ℂ) :
    ((a / t : ℝ) : ℂ) ^ (-s) = (t : ℂ) ^ s * (a : ℂ) ^ (-s) := by
  have hat : 0 < a / t := div_pos ha ht
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hatc : ((a / t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hat.ne'
  rw [cpow_def_of_ne_zero hatc, cpow_def_of_ne_zero htc, cpow_def_of_ne_zero hac,
    ← ofReal_log hat.le, ← ofReal_log ht.le, ← ofReal_log ha.le,
    Real.log_div ha.ne' ht.ne', ofReal_sub, ← Complex.exp_add]
  congr 1
  ring

/-- Scaling law for `agmonPower` under division by a positive constant `t > 0`. -/
theorem agmonPower_div_pos (μ : ℝ) {t : ℝ} (ht : 0 < t) (s : ℂ) :
    agmonPower (μ / t) s = (t : ℂ) ^ s * agmonPower μ s := by
  rcases lt_trichotomy μ 0 with hneg | rfl | hpos
  · have hdiv_neg : μ / t < 0 := div_neg_of_neg_of_pos hneg ht
    have hpos1 : ¬ 0 < μ / t := not_lt.mpr hdiv_neg.le
    have hpos2 : ¬ 0 < μ := not_lt.mpr hneg.le
    simp only [agmonPower, hpos1, hpos2, ↓reduceIte, hdiv_neg, hneg]
    rw [show -(μ / t) = (-μ) / t by ring, ofReal_pos_cpow_div (neg_pos.mpr hneg) ht s]
    ring
  · simp [agmonPower]
  · have hdiv_pos : 0 < μ / t := div_pos hpos ht
    rw [agmonPower_of_pos hdiv_pos, agmonPower_of_pos hpos, ofReal_pos_cpow_div hpos ht s]

end EigenspacesAndAgmonPower

/-! ### Spectral Dirichlet Series, Analytic Continuation Uniqueness, and Regularized Value -/

section SpectralZeta

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unconditional spectral Dirichlet series `∑' μ : ℝ, mult(μ) * agmonPower μ s` of `T`. -/
def spectralDirichletSeries (T : H →ₗ.[ℂ] H) (s : ℂ) : ℂ :=
  ∑' μ : ℝ, (T.eigenMultiplicity μ : ℂ) * agmonPower μ s

/-- Unfolding identity for `LinearPMap.spectralDirichletSeries`. -/
theorem spectralDirichletSeries_def (T : H →ₗ.[ℂ] H) (s : ℂ) :
    T.spectralDirichletSeries s = ∑' μ : ℝ, (T.eigenMultiplicity μ : ℂ) * agmonPower μ s := by
  rfl

/-- On a nonnegative operator (`HasLowerBound 0`), `spectralDirichletSeries` sums strictly positive
eigenvalues `(μ : ℂ) ^ (-s)` only. -/
theorem spectralDirichletSeries_eq_tsum_pos {T : H →ₗ.[ℂ] H} (hT : T.HasLowerBound 0) (s : ℂ) :
    T.spectralDirichletSeries s =
      ∑' μ : {μ : ℝ // 0 < μ}, (T.eigenMultiplicity μ.1 : ℂ) * (μ.1 : ℂ) ^ (-s) := by
  rw [spectralDirichletSeries_def, ← tsum_subtype_eq_of_support_subset
    (s := {μ : ℝ | 0 < μ})]
  · refine tsum_congr fun μ ↦ ?_
    rw [agmonPower_of_pos μ.2]
  · intro μ hμ
    rw [Function.mem_support] at hμ
    by_contra hle
    have hlt_or_eq : μ < 0 ∨ μ = 0 := lt_or_eq_of_le (not_lt.mp hle)
    rcases hlt_or_eq with hneg | rfl
    · rw [eigenMultiplicity_eq_zero_of_neg hT hneg, Nat.cast_zero, zero_mul] at hμ
      exact hμ rfl
    · rw [agmonPower_zero, mul_zero] at hμ
      exact hμ rfl

/-- Predicate stating that `ζ : ℂ → ℂ` is the meromorphic spectral zeta continuation of `T`,
analytic on `ℂ \ {1}`, normalized by `ζ 1 = 0`, and agreeing with `T.spectralDirichletSeries` on a
right half-plane `{s | R < s.re}` where the eigenvalue series is summable. -/
def IsSpectralZetaContinuation (T : H →ₗ.[ℂ] H) (ζ : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ ζ {s : ℂ | s ≠ 1} ∧ ζ 1 = 0 ∧
    ∃ R : ℝ, ∀ s : ℂ, R < s.re →
      Summable (fun μ : ℝ ↦ (T.eigenMultiplicity μ : ℂ) * agmonPower μ s) ∧
      ζ s = T.spectralDirichletSeries s

/-- Unfolding characterization of `IsSpectralZetaContinuation`. -/
@[simp, grind =]
theorem isSpectralZetaContinuation_iff (T : H →ₗ.[ℂ] H) (ζ : ℂ → ℂ) :
    T.IsSpectralZetaContinuation ζ ↔
      AnalyticOnNhd ℂ ζ {s : ℂ | s ≠ 1} ∧ ζ 1 = 0 ∧
        ∃ R : ℝ, ∀ s : ℂ, R < s.re →
          Summable (fun μ : ℝ ↦ (T.eigenMultiplicity μ : ℂ) * agmonPower μ s) ∧
          ζ s = T.spectralDirichletSeries s := by
  rfl

private theorem isPreconnected_compl_one_complex : IsPreconnected ({s : ℂ | s ≠ 1}) := by
  have hfin : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI]
    simp
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank ℝ ℂ, hfin]
    norm_num
  simpa only [compl_singleton_eq] using
    (isConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isPreconnected

/-- **Identity-theorem uniqueness of the meromorphic spectral zeta function**: at most one
normalized function `ζ : ℂ → ℂ` satisfies `T.IsSpectralZetaContinuation ζ`. -/
theorem IsSpectralZetaContinuation.eq_of_isSpectralZetaContinuation {T : H →ₗ.[ℂ] H}
    {ζ₁ ζ₂ : ℂ → ℂ} (h₁ : T.IsSpectralZetaContinuation ζ₁)
    (h₂ : T.IsSpectralZetaContinuation ζ₂) : ζ₁ = ζ₂ := by
  rcases h₁ with ⟨ha₁, h1₁, R₁, hR₁⟩
  rcases h₂ with ⟨ha₂, h1₂, R₂, hR₂⟩
  let B : ℝ := max 1 (max R₁ R₂)
  let z₀ : ℂ := ((B + 1 : ℝ) : ℂ)
  have hz₀_re : B < z₀.re := by simp [z₀, B]
  have hz₀_mem : z₀ ∈ ({s : ℂ | s ≠ 1}) := by
    intro hEq
    have hre : z₀.re = 1 := by rw [hEq]; simp
    have h1le : 1 ≤ B := le_max_left 1 _
    linarith
  have hev : ζ₁ =ᶠ[𝓝 z₀] ζ₂ := by
    have hopen : IsOpen {s : ℂ | B < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hz₀_re] with s hs
    have hs₁ : R₁ < s.re := (le_trans (le_max_left R₁ R₂) (le_max_right 1 _)).trans_lt hs
    have hs₂ : R₂ < s.re := (le_trans (le_max_right R₁ R₂) (le_max_right 1 _)).trans_lt hs
    exact (hR₁ s hs₁).2.trans (hR₂ s hs₂).2.symm
  have hEqOn := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ha₁ ha₂
    isPreconnected_compl_one_complex hz₀_mem hev
  funext s
  by_cases hs : s = 1
  · rw [hs, h1₁, h1₂]
  · exact hEqOn hs

/-- Canonical meromorphic spectral zeta function `ζ_T : ℂ → ℂ` of `T : H →ₗ.[ℂ] H` (`0` if `T`
admits no meromorphic spectral zeta continuation). -/
def spectralZeta (T : H →ₗ.[ℂ] H) : ℂ → ℂ := by
  classical
  exact if h : ∃ ζ : ℂ → ℂ, T.IsSpectralZetaContinuation ζ then Classical.choose h else 0

/-- Unfolding identity for `LinearPMap.spectralZeta` when a continuation exists. -/
theorem IsSpectralZetaContinuation.spectralZeta_eq {T : H →ₗ.[ℂ] H} {ζ : ℂ → ℂ}
    (hζ : T.IsSpectralZetaContinuation ζ) : T.spectralZeta = ζ := by
  classical
  have hex : ∃ f, T.IsSpectralZetaContinuation f := ⟨ζ, hζ⟩
  rw [spectralZeta, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).eq_of_isSpectralZetaContinuation hζ

/-- Zeta-regularized spectral determinant `exp(-Re ζ_T'(0))` of `T`. -/
def spectralDet (T : H →ₗ.[ℂ] H) : ℝ :=
  Real.exp (-(deriv T.spectralZeta 0).re)

/-- Unfolding identity for `LinearPMap.spectralDet`. -/
theorem spectralDet_def (T : H →ₗ.[ℂ] H) :
    T.spectralDet = Real.exp (-(deriv T.spectralZeta 0).re) := by
  rfl

/-- Predicate stating that `T` admits a meromorphic spectral zeta continuation whose pole-subtracted
limit `lim_{s → 1, s ≠ 1} (ζ_T(s) - A / (4π(s - 1)))` equals `(val : ℂ)`. -/
def HasRegZetaOne (T : H →ₗ.[ℂ] H) (A val : ℝ) : Prop :=
  (∃ ζ : ℂ → ℂ, T.IsSpectralZetaContinuation ζ) ∧
    Tendsto (fun s : ℂ ↦ T.spectralZeta s - (A : ℂ) / (4 * Real.pi * (s - 1)))
      (𝓝[≠] (1 : ℂ)) (𝓝 (val : ℂ))

/-- Unfolding characterization of `LinearPMap.HasRegZetaOne`. -/
@[simp, grind =]
theorem hasRegZetaOne_iff (T : H →ₗ.[ℂ] H) (A val : ℝ) :
    T.HasRegZetaOne A val ↔
      (∃ ζ : ℂ → ℂ, T.IsSpectralZetaContinuation ζ) ∧
        Tendsto (fun s : ℂ ↦ T.spectralZeta s - (A : ℂ) / (4 * Real.pi * (s - 1)))
          (𝓝[≠] (1 : ℂ)) (𝓝 (val : ℂ)) := by
  rfl

/-- Canonical regularized spectral zeta value at `s = 1`,
`Re (lim_{s → 1, s ≠ 1} (ζ_T(s) - A / (4π(s - 1))))`. -/
def regZetaOne (T : H →ₗ.[ℂ] H) (A : ℝ) : ℝ :=
  (limUnder (𝓝[≠] (1 : ℂ))
    (fun s : ℂ ↦ T.spectralZeta s - (A : ℂ) / (4 * Real.pi * (s - 1)))).re

/-- Unfolding identity for `LinearPMap.regZetaOne`. -/
theorem regZetaOne_def (T : H →ₗ.[ℂ] H) (A : ℝ) :
    T.regZetaOne A =
      (limUnder (𝓝[≠] (1 : ℂ))
        (fun s : ℂ ↦ T.spectralZeta s - (A : ℂ) / (4 * Real.pi * (s - 1)))).re := by
  rfl

/-- Evaluation of `T.regZetaOne A` from `T.HasRegZetaOne A val`. -/
theorem HasRegZetaOne.regZetaOne_eq {T : H →ₗ.[ℂ] H} {A val : ℝ}
    (h : T.HasRegZetaOne A val) : T.regZetaOne A = val := by
  rw [regZetaOne_def, h.2.limUnder_eq, ofReal_re]

/-- Scale-homogeneous regularized spectral zeta invariant at `s = 1`:
`tildeRegZetaOne T A = regZetaOne T A - A * log A / (4π)`. -/
def tildeRegZetaOne (T : H →ₗ.[ℂ] H) (A : ℝ) : ℝ :=
  T.regZetaOne A - A * Real.log A / (4 * Real.pi)

/-- Unfolding identity for `LinearPMap.tildeRegZetaOne`. -/
theorem tildeRegZetaOne_def (T : H →ₗ.[ℂ] H) (A : ℝ) :
    T.tildeRegZetaOne A = T.regZetaOne A - A * Real.log A / (4 * Real.pi) := by
  rfl

/-- **Additive multiplicity decomposition for `IsSpectralZetaContinuation` and `HasRegZetaOne`**:
if `T` has geometric multiplicities equal to the sum of those of `T₁` and `T₂` at all nonzero
eigenvalues, then `T.spectralZeta = T₁.spectralZeta + T₂.spectralZeta` and `regZetaOne` adds. -/
theorem HasRegZetaOne.add_of_eigenMultiplicity
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {T : H →ₗ.[ℂ] H} {T₁ : H₁ →ₗ.[ℂ] H₁} {T₂ : H₂ →ₗ.[ℂ] H₂}
    {A₁ val₁ A₂ val₂ : ℝ}
    (h₁ : T₁.HasRegZetaOne A₁ val₁) (h₂ : T₂.HasRegZetaOne A₂ val₂)
    (hmult : ∀ μ : ℝ, μ ≠ 0 →
      T.eigenMultiplicity μ = T₁.eigenMultiplicity μ + T₂.eigenMultiplicity μ) :
    T.spectralZeta = T₁.spectralZeta + T₂.spectralZeta ∧
      T.HasRegZetaOne (A₁ + A₂) (val₁ + val₂) := by
  rcases h₁ with ⟨⟨ζ₁, ha₁, h1₁, R₁, hR₁⟩, ht₁⟩
  rcases h₂ with ⟨⟨ζ₂, ha₂, h1₂, R₂, hR₂⟩, ht₂⟩
  have hζ₁ : T₁.IsSpectralZetaContinuation ζ₁ := ⟨ha₁, h1₁, R₁, hR₁⟩
  have hζ₂ : T₂.IsSpectralZetaContinuation ζ₂ := ⟨ha₂, h1₂, R₂, hR₂⟩
  have hsum_cont : T.IsSpectralZetaContinuation (ζ₁ + ζ₂) := by
    refine ⟨fun s hs ↦ (ha₁ s hs).add (ha₂ s hs), by simp [h1₁, h1₂], max R₁ R₂, fun s hs ↦ ?_⟩
    obtain ⟨hs₁, heq₁⟩ := hR₁ s ((le_max_left R₁ R₂).trans_lt hs)
    obtain ⟨hs₂, heq₂⟩ := hR₂ s ((le_max_right R₁ R₂).trans_lt hs)
    have hterm : ∀ μ : ℝ,
        (T.eigenMultiplicity μ : ℂ) * agmonPower μ s =
          (T₁.eigenMultiplicity μ : ℂ) * agmonPower μ s +
            (T₂.eigenMultiplicity μ : ℂ) * agmonPower μ s := by
      intro μ
      by_cases hμ : μ = 0
      · simp [hμ]
      · rw [hmult μ hμ, Nat.cast_add, add_mul]
    refine ⟨(hs₁.add hs₂).congr fun μ ↦ (hterm μ).symm, ?_⟩
    simp only [Pi.add_apply, heq₁, heq₂, spectralDirichletSeries_def, ← hs₁.tsum_add hs₂]
    exact tsum_congr fun μ ↦ (hterm μ).symm
  have hzeta_eq : T.spectralZeta = T₁.spectralZeta + T₂.spectralZeta := by
    rw [hsum_cont.spectralZeta_eq, hζ₁.spectralZeta_eq, hζ₂.spectralZeta_eq]
  refine ⟨hzeta_eq, ⟨⟨ζ₁ + ζ₂, hsum_cont⟩, ?_⟩⟩
  have hadd := ht₁.add ht₂
  rw [← ofReal_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hzeta_eq, Pi.add_apply, ofReal_add]
  field_simp [hs_sub, hpi]
  ring

end SpectralZeta

/-! ### Homothety Scaling Laws (`t⁻¹ • T`) and `Aˢ` Regularization -/

section HomothetyScaling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Inverse-metric rescaled operator `t⁻¹ • T` on the same domain `T.domain`, modeling the
Laplacian under a metric homothety `g' = t g`. -/
@[expose]
def scaleInv (T : H →ₗ.[ℂ] H) (t : ℝ) : H →ₗ.[ℂ] H where
  domain := T.domain
  toFun := ((t⁻¹ : ℝ) : ℂ) • T.toFun

/-- Domain of `T.scaleInv t` equals `T.domain`. -/
@[simp, grind =]
theorem scaleInv_domain (T : H →ₗ.[ℂ] H) (t : ℝ) : (T.scaleInv t).domain = T.domain :=
  rfl

/-- Pointwise evaluation of `T.scaleInv t`. -/
@[simp, grind =]
theorem scaleInv_apply (T : H →ₗ.[ℂ] H) (t : ℝ) (x : T.domain) :
    T.scaleInv t x = ((t⁻¹ : ℝ) : ℂ) • T x :=
  rfl

/-- Eigenspace shift under `scaleInv`: for `t > 0`,
`(T.scaleInv t).eigenspace μ = T.eigenspace (t * μ)`. -/
theorem eigenspace_scaleInv (T : H →ₗ.[ℂ] H) {t : ℝ} (ht : 0 < t) (μ : ℝ) :
    (T.scaleInv t).eigenspace μ = T.eigenspace (t * μ) := by
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  ext v
  simp only [mem_eigenspace_iff, scaleInv_domain]
  refine exists_congr fun hv ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · change ((t⁻¹ : ℝ) : ℂ) • T ⟨v, hv⟩ = (μ : ℂ) • v at h
    have hmul := congrArg ((t : ℂ) • ·) h
    simp only [smul_smul, ofReal_inv, mul_inv_cancel₀ htc, one_smul, ← ofReal_mul] at hmul
    exact hmul
  · change ((t⁻¹ : ℝ) : ℂ) • T ⟨v, hv⟩ = (μ : ℂ) • v
    rw [h, smul_smul, ofReal_inv, ofReal_mul, inv_mul_cancel_left₀ htc]

/-- Multiplicity shift under `scaleInv`: for `t > 0`,
`(T.scaleInv t).eigenMultiplicity μ = T.eigenMultiplicity (t * μ)`. -/
theorem eigenMultiplicity_scaleInv (T : H →ₗ.[ℂ] H) {t : ℝ} (ht : 0 < t) (μ : ℝ) :
    (T.scaleInv t).eigenMultiplicity μ = T.eigenMultiplicity (t * μ) := by
  rw [eigenMultiplicity_def, eigenMultiplicity_def, eigenspace_scaleInv T ht μ]

/-- Meromorphic spectral zeta continuation transfers to `T.scaleInv t` (`t > 0`) via multiplication
by `(t : ℂ) ^ s` off `s = 1`. -/
theorem IsSpectralZetaContinuation.scaleInv {T : H →ₗ.[ℂ] H} {ζ : ℂ → ℂ}
    (hζ : T.IsSpectralZetaContinuation ζ) {t : ℝ} (ht : 0 < t) :
    (T.scaleInv t).IsSpectralZetaContinuation
      (fun s : ℂ ↦ if s = 1 then 0 else (t : ℂ) ^ s * ζ s) := by
  rcases hζ with ⟨ha, _, R, hR⟩
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  refine ⟨?_, by simp, max R 1, fun s hs ↦ ?_⟩
  · intro s hs
    have hcpow : AnalyticAt ℂ (fun w : ℂ ↦ (t : ℂ) ^ w) s := by
      have heq : (fun w : ℂ ↦ (t : ℂ) ^ w) =
          fun w : ℂ ↦ Complex.exp (Complex.log (t : ℂ) * w) := by
        funext w; exact cpow_def_of_ne_zero htc w
      rw [heq]
      exact (analyticAt_const.mul analyticAt_id).cexp
    have hprod : AnalyticAt ℂ (fun w : ℂ ↦ (t : ℂ) ^ w * ζ w) s := hcpow.mul (ha s hs)
    refine hprod.congr ?_
    have hopen : IsOpen ({w : ℂ | w ≠ 1}) := isOpen_ne
    filter_upwards [hopen.mem_nhds hs] with w hw
    simp [hw]
  · have hsR : R < s.re := (le_max_left R 1).trans_lt hs
    have hs1 : s ≠ 1 := by
      intro hEq
      have hre : s.re = 1 := by rw [hEq]; simp
      have hle : 1 ≤ max R 1 := le_max_right R 1
      linarith
    obtain ⟨hsum, hEq⟩ := hR s hsR
    let e : ℝ ≃ ℝ := Equiv.mulLeft₀ t ht.ne'
    have hterm : ∀ μ : ℝ,
        ((T.scaleInv t).eigenMultiplicity (e.symm μ) : ℂ) * agmonPower (e.symm μ) s =
          (t : ℂ) ^ s * ((T.eigenMultiplicity μ : ℂ) * agmonPower μ s) := by
      intro μ
      have he_symm : e.symm μ = μ / t := by
        simp [e, Equiv.mulLeft₀, div_eq_inv_mul, mul_comm]
      have hte : t * e.symm μ = μ := e.apply_symm_apply μ
      rw [eigenMultiplicity_scaleInv T ht, hte, he_symm, agmonPower_div_pos μ ht s]
      ring
    have hsum' : Summable (fun ν : ℝ ↦
        ((T.scaleInv t).eigenMultiplicity ν : ℂ) * agmonPower ν s) := by
      rw [← e.symm.summable_iff]
      refine (hsum.mul_left ((t : ℂ) ^ s)).congr fun μ ↦ (hterm μ).symm
    refine ⟨hsum', ?_⟩
    simp only [hs1, ↓reduceIte, spectralDirichletSeries_def]
    rw [← e.symm.tsum_eq]
    calc
      (t : ℂ) ^ s * ζ s
        = (t : ℂ) ^ s * ∑' μ : ℝ, (T.eigenMultiplicity μ : ℂ) * agmonPower μ s := by
            rw [hEq, spectralDirichletSeries_def]
      _ = ∑' μ : ℝ, (t : ℂ) ^ s * ((T.eigenMultiplicity μ : ℂ) * agmonPower μ s) :=
            (tsum_mul_left).symm
      _ = ∑' μ : ℝ, ((T.scaleInv t).eigenMultiplicity (e.symm μ) : ℂ) *
            agmonPower (e.symm μ) s := tsum_congr fun μ ↦ (hterm μ).symm

/-- For `t > 0` and `s ≠ 1`, `(T.scaleInv t).spectralZeta s = (t : ℂ) ^ s * T.spectralZeta s`
whenever `T` admits a meromorphic spectral zeta continuation. -/
theorem spectralZeta_scaleInv {T : H →ₗ.[ℂ] H} {t : ℝ} (ht : 0 < t)
    (hex : ∃ ζ, T.IsSpectralZetaContinuation ζ) {s : ℂ} (hs : s ≠ 1) :
    (T.scaleInv t).spectralZeta s = (t : ℂ) ^ s * T.spectralZeta s := by
  obtain ⟨ζ, hζ⟩ := hex
  rw [hζ.spectralZeta_eq, (hζ.scaleInv ht).spectralZeta_eq]
  simp [hs]

private theorem tendsto_cpow_sub_div_sub_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℂ ↦ ((c : ℂ) ^ s - (c : ℂ)) / (s - 1))
      (𝓝[≠] (1 : ℂ)) (𝓝 ((c * Real.log c : ℝ) : ℂ)) := by
  have hcc : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hd : HasDerivAt (fun s : ℂ ↦ (c : ℂ) ^ s) ((c * Real.log c : ℝ) : ℂ) 1 := by
    have h1 := (hasDerivAt_id (1 : ℂ)).const_cpow (c := (c : ℂ)) (Or.inl hcc)
    refine h1.congr_deriv ?_
    simp [← ofReal_log hc.le]
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd)
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp [slope_def_field, cpow_one, div_eq_inv_mul, mul_comm]

/-- **Homothety transformation law for `HasRegZetaOne`**: under `T' = t⁻¹ • T` and `A' = t * A`
(`t > 0`), `regZetaOne` transforms as `t * val + t * A * log t / (4π)`. -/
theorem HasRegZetaOne.scaleInv {T : H →ₗ.[ℂ] H} {A val t : ℝ}
    (h : T.HasRegZetaOne A val) (ht : 0 < t) :
    (T.scaleInv t).HasRegZetaOne (t * A) (t * val + t * A * Real.log t / (4 * Real.pi)) := by
  rcases h with ⟨hex, htend⟩
  obtain ⟨ζ, hζ⟩ := hex
  refine ⟨⟨_, hζ.scaleInv ht⟩, ?_⟩
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hcont_t : Tendsto (fun s : ℂ ↦ (t : ℂ) ^ s) (𝓝[≠] (1 : ℂ)) (𝓝 (t : ℂ)) := by
    have hc : ContinuousAt (fun s : ℂ ↦ (t : ℂ) ^ s) 1 :=
      continuousAt_const_cpow htc
    simpa only [cpow_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hterm1 : Tendsto
      (fun s : ℂ ↦ (t : ℂ) ^ s * (T.spectralZeta s - (A : ℂ) / (4 * Real.pi * (s - 1))))
      (𝓝[≠] (1 : ℂ)) (𝓝 ((t * val : ℝ) : ℂ)) := by
    simpa only [ofReal_mul] using hcont_t.mul htend
  have hterm2 : Tendsto
      (fun s : ℂ ↦ (((t : ℂ) ^ s - (t : ℂ)) / (s - 1)) * ((A : ℂ) / (4 * Real.pi)))
      (𝓝[≠] (1 : ℂ)) (𝓝 ((t * A * Real.log t / (4 * Real.pi) : ℝ) : ℂ)) := by
    have hmul := (tendsto_cpow_sub_div_sub_one ht).mul
      (tendsto_const_nhds (x := ((A : ℂ) / (4 * Real.pi))))
    refine hmul.congr' (Eventually.of_forall fun _ ↦ rfl) |>.trans ?_
    apply le_of_eq
    congr 1
    push_cast
    ring
  have hsum := hterm1.add hterm2
  rw [← ofReal_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [spectralZeta_scaleInv ht ⟨ζ, hζ⟩ hs, ofReal_mul]
  field_simp [hs_sub, hpi]
  ring

/-- **Homothety transformation law for `regZetaOne`** under `t⁻¹ • T` (`t > 0`). -/
theorem regZetaOne_scaleInv {T : H →ₗ.[ℂ] H} {A val t : ℝ}
    (h : T.HasRegZetaOne A val) (ht : 0 < t) :
    (T.scaleInv t).regZetaOne (t * A) =
      t * T.regZetaOne A + t * A * Real.log t / (4 * Real.pi) := by
  rw [h.regZetaOne_eq, (h.scaleInv ht).regZetaOne_eq]

/-- **Exact scale-homogeneity of `tildeRegZetaOne`**: for `0 < A` and `0 < t`,
`(T.scaleInv t).tildeRegZetaOne (t * A) = t * T.tildeRegZetaOne A`. -/
theorem tildeRegZetaOne_scaleInv {T : H →ₗ.[ℂ] H} {A val t : ℝ}
    (h : T.HasRegZetaOne A val) (hA : 0 < A) (ht : 0 < t) :
    (T.scaleInv t).tildeRegZetaOne (t * A) = t * T.tildeRegZetaOne A := by
  rw [tildeRegZetaOne_def, tildeRegZetaOne_def, regZetaOne_scaleInv h ht,
    Real.log_mul ht.ne' hA.ne']
  ring

/-- **`Aˢ`-pole regularization limit**: replacing `A` by `A ^ s` in the pole subtraction yields
`T.tildeRegZetaOne A` when `0 < A`. -/
theorem tendsto_spectralZeta_sub_cpow_div {T : H →ₗ.[ℂ] H} {A val : ℝ}
    (h : T.HasRegZetaOne A val) (hA : 0 < A) :
    Tendsto (fun s : ℂ ↦ T.spectralZeta s - (A : ℂ) ^ s / (4 * Real.pi * (s - 1)))
      (𝓝[≠] (1 : ℂ)) (𝓝 ((T.tildeRegZetaOne A : ℝ) : ℂ)) := by
  have hval : val = T.regZetaOne A := h.regZetaOne_eq.symm
  have hsub := h.2.sub ((tendsto_cpow_sub_div_sub_one hA).mul
    (tendsto_const_nhds (x := (1 : ℂ) / (4 * Real.pi))))
  rw [tildeRegZetaOne_def, ← hval]
  have htarget :
      (val : ℂ) - ((A * Real.log A : ℝ) : ℂ) * ((1 : ℂ) / (4 * Real.pi)) =
        ((val - A * Real.log A / (4 * Real.pi) : ℝ) : ℂ) := by
    push_cast; ring
  rw [htarget] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hs_sub, hpi]
  ring

end HomothetyScaling

section UnitaryAndFriedrichsScaling

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Unitary conjugation `LinearPMap.unitaryConj U T` preserves geometric multiplicities at every
real scalar `μ`. -/
@[simp, grind =]
theorem eigenMultiplicity_unitaryConj (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (μ : ℝ) :
    (unitaryConj U T).eigenMultiplicity μ = T.eigenMultiplicity μ := by
  have heq : ∀ v : T.eigenspace μ, U (v : H) ∈ (unitaryConj U T).eigenspace μ := by
    intro v
    rcases (mem_eigenspace_iff T μ v.1).mp v.2 with ⟨hv, hTv⟩
    rw [mem_eigenspace_iff]
    refine ⟨map_mem_unitaryConj_domain U T ⟨v.1, hv⟩, ?_⟩
    rw [unitaryConj_apply_map U T ⟨v.1, hv⟩, hTv, U.map_smul]
  have hsymm : ∀ w : (unitaryConj U T).eigenspace μ, U.symm (w : H') ∈ T.eigenspace μ := by
    intro w
    rcases (mem_eigenspace_iff (unitaryConj U T) μ w.1).mp w.2 with ⟨hw, hTw⟩
    rw [mem_eigenspace_iff]
    have hw' : U.symm w.1 ∈ T.domain := (mem_unitaryConj_domain_iff (U := U) (A := T)).mp hw
    refine ⟨hw', ?_⟩
    have h1 := congrArg U.symm hTw
    rw [unitaryConj_apply U T ⟨w.1, hw⟩, U.symm_apply_apply, U.symm.map_smul] at h1
    exact h1
  let e : T.eigenspace μ ≃ₗ[ℂ] (unitaryConj U T).eigenspace μ :=
    { toFun := fun v ↦ ⟨U v.1, heq v⟩
      map_add' := fun u v ↦ Subtype.ext (U.map_add u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (U.map_smul c u.1)
      invFun := fun w ↦ ⟨U.symm w.1, hsymm w⟩
      left_inv := fun v ↦ Subtype.ext (U.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (U.apply_symm_apply w.1) }
  rw [eigenMultiplicity_def, eigenMultiplicity_def, e.finrank_eq]

/-- Unitary conjugation preserves `IsSpectralZetaContinuation`. -/
theorem IsSpectralZetaContinuation.unitaryConj {T : H →ₗ.[ℂ] H} {ζ : ℂ → ℂ}
    (hζ : T.IsSpectralZetaContinuation ζ) (U : H ≃ₗᵢ[ℂ] H') :
    (LinearPMap.unitaryConj U T).IsSpectralZetaContinuation ζ := by
  rcases hζ with ⟨ha, h1, R, hR⟩
  refine ⟨ha, h1, R, fun s hs ↦ ?_⟩
  obtain ⟨hsum, hEq⟩ := hR s hs
  refine ⟨hsum.congr fun μ ↦ by simp [eigenMultiplicity_unitaryConj], ?_⟩
  rw [hEq]
  simp [spectralDirichletSeries_def, eigenMultiplicity_unitaryConj]

/-- Unitary conjugation leaves `spectralZeta` invariant. -/
@[simp, grind =]
theorem spectralZeta_unitaryConj (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) :
    (unitaryConj U T).spectralZeta = T.spectralZeta := by
  by_cases hex : ∃ ζ, T.IsSpectralZetaContinuation ζ
  · obtain ⟨ζ, hζ⟩ := hex
    rw [hζ.spectralZeta_eq, (hζ.unitaryConj U).spectralZeta_eq]
  · have hex' : ¬ ∃ ζ, (unitaryConj U T).IsSpectralZetaContinuation ζ := by
      rintro ⟨ζ, hζ⟩
      refine hex ⟨ζ, ?_⟩
      simpa only [unitaryConj_symm_unitaryConj] using hζ.unitaryConj U.symm
    classical
    rw [spectralZeta, dite_eq_right_of_eq_false (eq_false hex'),
      spectralZeta, dite_eq_right_of_eq_false (eq_false hex)]

/-- Unitary conjugation preserves `HasRegZetaOne`. -/
theorem HasRegZetaOne.unitaryConj {T : H →ₗ.[ℂ] H} {A val : ℝ}
    (h : T.HasRegZetaOne A val) (U : H ≃ₗᵢ[ℂ] H') :
    (LinearPMap.unitaryConj U T).HasRegZetaOne A val := by
  rcases h with ⟨⟨ζ, hζ⟩, htend⟩
  refine ⟨⟨ζ, hζ.unitaryConj U⟩, ?_⟩
  simpa only [spectralZeta_unitaryConj] using htend

/-- Unitary conjugation leaves `regZetaOne` invariant. -/
@[simp, grind =]
theorem regZetaOne_unitaryConj (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (A : ℝ) :
    (unitaryConj U T).regZetaOne A = T.regZetaOne A := by
  simp [regZetaOne_def, spectralZeta_unitaryConj]

/-- Unitary conjugation leaves `tildeRegZetaOne` invariant. -/
@[simp, grind =]
theorem tildeRegZetaOne_unitaryConj (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (A : ℝ) :
    (unitaryConj U T).tildeRegZetaOne A = T.tildeRegZetaOne A := by
  simp [tildeRegZetaOne_def, regZetaOne_unitaryConj]

private theorem norm_sq_shiftedForm_le {T : H →ₗ.[ℂ] H} (hsym : T.IsFormalAdjoint T)
    (hbound : T.HasLowerBound 0) (u v : T.domain) :
    ‖⟪(u : H), T v + (v : H)⟫_ℂ‖ ^ 2 ≤
      (RCLike.re ⟪(u : H), T u⟫_ℂ + ‖(u : H)‖ ^ 2) *
        (RCLike.re ⟪(v : H), T v⟫_ℂ + ‖(v : H)‖ ^ 2) := by
  let Q : T.domain → T.domain → ℂ := fun a b ↦ ⟪(a : H), T b + (b : H)⟫_ℂ
  have hconj : ∀ a b : T.domain, Q b a = starRingEnd ℂ (Q a b) := by
    intro a b
    dsimp only [Q]
    rw [inner_add_right, inner_add_right, (starRingEnd ℂ).map_add,
      inner_conj_symm (b : H) (a : H), inner_conj_symm (T b) (a : H), hsym b a]
  have hre : ∀ a : T.domain, (Q a a).re = RCLike.re ⟪(a : H), T a⟫_ℂ + ‖(a : H)‖ ^ 2 := by
    intro a
    dsimp only [Q]
    rw [inner_add_right, Complex.add_re]
    have haa : (⟪(a : H), (a : H)⟫_ℂ).re = ‖(a : H)‖ ^ 2 :=
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (a : H)).symm
    rw [haa]
    rfl
  have hnonneg : ∀ a : T.domain, 0 ≤ (Q a a).re := by
    intro a
    have hb := hbound a
    rw [zero_mul] at hb
    linarith [hre a, hb, sq_nonneg ‖(a : H)‖]
  rw [← hre u, ← hre v]
  change ‖Q u v‖ ^ 2 ≤ (Q u u).re * (Q v v).re
  by_cases hz : ‖Q u v‖ = 0
  · rw [hz, sq, zero_mul]
    exact mul_nonneg (hnonneg u) (hnonneg v)
  · have hpos : 0 < ‖Q u v‖ ^ 2 := sq_pos_of_ne_zero hz
    have hquad : ∀ s : ℝ,
        0 ≤ (Q u u).re - 2 * s * ‖Q u v‖ ^ 2 + s ^ 2 * ‖Q u v‖ ^ 2 * (Q v v).re := by
      intro s
      let α : ℂ := (s : ℂ) * starRingEnd ℂ (Q u v)
      have h0 := hnonneg (u - α • v)
      have hexp : Q (u - α • v) (u - α • v) =
          Q u u - α * Q u v - starRingEnd ℂ α * Q v u +
            (starRingEnd ℂ α * α) * Q v v := by
        dsimp only [Q]
        rw [Submodule.coe_sub, Submodule.coe_smul_of_tower, LinearPMap.map_sub,
          LinearPMap.map_smul, sub_add_sub_comm, ← smul_add, inner_sub_left,
          inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
          inner_smul_right, inner_smul_right]
        ring
      have hcz : (starRingEnd ℂ (Q u v) * Q u v).re = ‖Q u v‖ ^ 2 := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
        exact Complex.ofReal_re _
      have h1 : (α * Q u v).re = s * ‖Q u v‖ ^ 2 := by
        dsimp only [α]
        rw [mul_assoc, Complex.re_ofReal_mul, hcz]
      have h2 : (starRingEnd ℂ α * Q v u).re = s * ‖Q u v‖ ^ 2 := by
        rw [hconj u v]
        dsimp only [α]
        rw [(starRingEnd ℂ).map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
          RingHom.id_apply, mul_assoc, mul_comm (Q u v) (starRingEnd ℂ (Q u v)),
          Complex.re_ofReal_mul, hcz]
      have h3 : ((starRingEnd ℂ α * α) * Q v v).re = s ^ 2 * ‖Q u v‖ ^ 2 * (Q v v).re := by
        have hαα : starRingEnd ℂ α * α = ((s ^ 2 * ‖Q u v‖ ^ 2 : ℝ) : ℂ) := by
          dsimp only [α]
          rw [(starRingEnd ℂ).map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
            RingHom.id_apply]
          calc ((s : ℂ) * Q u v) * ((s : ℂ) * starRingEnd ℂ (Q u v))
              = ((s ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (Q u v) * Q u v) := by push_cast; ring
            _ = ((s ^ 2 * ‖Q u v‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        rw [hαα, Complex.re_ofReal_mul]
      rw [hexp, Complex.add_re, Complex.sub_re, Complex.sub_re, h1, h2, h3] at h0
      linarith
    rcases eq_or_lt_of_le (hnonneg v) with hv0 | hv_pos
    · exfalso
      have h := hquad (((Q u u).re + 1) / (2 * ‖Q u v‖ ^ 2))
      rw [← hv0, mul_zero, add_zero] at h
      have hcancel : 2 * (((Q u u).re + 1) / (2 * ‖Q u v‖ ^ 2)) * ‖Q u v‖ ^ 2 =
          (Q u u).re + 1 := by
        field_simp [hpos.ne']
      linarith
    · have h := hquad (1 / (Q v v).re)
      have hsimp : 2 * (1 / (Q v v).re) * ‖Q u v‖ ^ 2 -
          (1 / (Q v v).re) ^ 2 * ‖Q u v‖ ^ 2 * (Q v v).re = ‖Q u v‖ ^ 2 / (Q v v).re := by
        field_simp [hv_pos.ne']
        ring
      have hle : ‖Q u v‖ ^ 2 / (Q v v).re ≤ (Q u u).re := by linarith
      rwa [div_le_iff₀ hv_pos] at hle

/-- **Form-core uniqueness of `LinearPMap.friedrichsExtension`**: any self-adjoint extension `A`
of a densely defined symmetric nonnegative operator `T` whose domain vectors are approximated in
`H` by Cauchy sequences in the shifted energy norm `Re ⟪u, T u⟫ + ‖u‖²` coincides with
`friedrichsExtension T hsym hbound`. -/
theorem eq_friedrichsExtension_of_energyCore [CompleteSpace H] {T A : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound 0)
    (hle : T ≤ A) (hsa : IsSelfAdjoint A)
    (hcore : ∀ y : A.domain, ∃ x : ℕ → T.domain,
      Tendsto (fun n ↦ (x n : H)) atTop (𝓝 (y : H)) ∧
      Tendsto (fun p : ℕ × ℕ ↦
        RCLike.re ⟪((x p.1 - x p.2 : T.domain) : H), T (x p.1 - x p.2)⟫_ℂ +
          ‖((x p.1 - x p.2 : T.domain) : H)‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0)) :
    A = friedrichsExtension T hsym hbound := by
  set F := friedrichsExtension T hsym hbound
  have hF_sa : IsSelfAdjoint F := isSelfAdjoint_friedrichsExtension T hd hsym hbound
  have hleF : T ≤ F := le_friedrichsExtension T hd hsym hbound
  suffices hAF : A ≤ F from hsa.eq_of_le hF_sa hAF
  have hpair : ∀ y : A.domain, ∃ u : F.domain, (y : H) = (u : H) ∧ A y = F u := by
    intro y
    obtain ⟨u, hu_eq⟩ := surjective_friedrichsExtension_sub_smul T hd hsym hbound
      (A y - ((0 - 1 : ℝ) : ℂ) • (y : H))
    change F u - ((0 - 1 : ℝ) : ℂ) • (u : H) = A y - ((0 - 1 : ℝ) : ℂ) • (y : H) at hu_eq
    have hshift : A y + (y : H) = F u + (u : H) := by
      have h1 : F u + (u : H) = F u - ((0 - 1 : ℝ) : ℂ) • (u : H) := by norm_num
      have h2 : A y + (y : H) = A y - ((0 - 1 : ℝ) : ℂ) • (y : H) := by norm_num
      rw [h1, h2, hu_eq]
    obtain ⟨x, hx_lim, hx_cau⟩ := hcore y
    obtain ⟨z, hz_lim, -, hz_cau⟩ :=
      exists_seq_tendsto_energy_friedrichsExtension T hd hsym hbound u
    let w : ℕ → T.domain := fun n ↦ x n - z n
    let E : T.domain → ℝ := fun v ↦ RCLike.re ⟪(v : H), T v⟫_ℂ + ‖(v : H)‖ ^ 2
    have hE_nonneg : ∀ v : T.domain, ‖(v : H)‖ ^ 2 ≤ E v := by
      intro v
      have hb := hbound v
      rw [zero_mul] at hb
      dsimp only [E]
      linarith
    have hE_para : ∀ a b : T.domain, E (a - b) ≤ 2 * E a + 2 * E b := by
      intro a b
      have hsum_nonneg : 0 ≤ E (a + b) := (sq_nonneg _).trans (hE_nonneg (a + b))
      have hid : E (a - b) + E (a + b) = 2 * E a + 2 * E b := by
        dsimp only [E]
        have h1 : RCLike.re ⟪((a - b : T.domain) : H), T (a - b)⟫_ℂ +
            RCLike.re ⟪((a + b : T.domain) : H), T (a + b)⟫_ℂ =
            2 * RCLike.re ⟪(a : H), T a⟫_ℂ + 2 * RCLike.re ⟪(b : H), T b⟫_ℂ := by
          simp only [Submodule.coe_sub, Submodule.coe_add, LinearPMap.map_sub, LinearPMap.map_add,
            inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
            _root_.map_sub, _root_.map_add]
          ring
        have h2 : ‖((a - b : T.domain) : H)‖ ^ 2 + ‖((a + b : T.domain) : H)‖ ^ 2 =
            2 * ‖(a : H)‖ ^ 2 + 2 * ‖(b : H)‖ ^ 2 := by
          simp only [Submodule.coe_sub, Submodule.coe_add]
          linarith [parallelogram_law_with_norm ℂ (a : H) (b : H)]
        linarith
      linarith
    have hw_cau : Tendsto (fun p : ℕ × ℕ ↦ E (w p.1 - w p.2)) (atTop ×ˢ atTop) (𝓝 0) := by
      have hx_cau' : Tendsto (fun p : ℕ × ℕ ↦ E (x p.1 - x p.2)) (atTop ×ˢ atTop) (𝓝 0) :=
        hx_cau
      have hz_cau' : Tendsto (fun p : ℕ × ℕ ↦ E (z p.1 - z p.2)) (atTop ×ˢ atTop) (𝓝 0) := by
        refine hz_cau.congr fun p ↦ ?_
        dsimp only [E]
        ring
      have hupper : Tendsto (fun p : ℕ × ℕ ↦ 2 * E (x p.1 - x p.2) + 2 * E (z p.1 - z p.2))
          (atTop ×ˢ atTop) (𝓝 (2 * 0 + 2 * 0)) :=
        (hx_cau'.const_mul 2).add (hz_cau'.const_mul 2)
      norm_num at hupper
      refine squeeze_zero (fun p ↦ (sq_nonneg _).trans (hE_nonneg _)) (fun p ↦ ?_) hupper
      have hsub : w p.1 - w p.2 = (x p.1 - x p.2) - (z p.1 - z p.2) := by
        dsimp only [w]; abel
      rw [hsub]
      exact hE_para _ _
    have hw_lim : Tendsto (fun m : ℕ ↦ (w m : H)) atTop (𝓝 ((y : H) - (u : H))) := by
      simpa only [w, Submodule.coe_sub] using hx_lim.sub hz_lim
    have hw_weak : ∀ m : ℕ, Tendsto (fun n : ℕ ↦ ⟪(w m : H), T (w n) + (w n : H)⟫_ℂ)
        atTop (𝓝 0) := by
      intro m
      have hcont_inner : Continuous (fun v : H ↦ ⟪T (w m) + (w m : H), v⟫_ℂ) :=
        continuous_const.inner continuous_id
      have hconv : Tendsto (fun n : ℕ ↦ ⟪T (w m) + (w m : H), (w n : H)⟫_ℂ) atTop
          (𝓝 ⟪T (w m) + (w m : H), (y : H) - (u : H)⟫_ℂ) :=
        (hcont_inner.tendsto ((y : H) - (u : H))).comp hw_lim
      have hzero : ⟪T (w m) + (w m : H), (y : H) - (u : H)⟫_ℂ = 0 := by
        have hTwA : T (w m) = A ⟨(w m : H), hle.1 (w m).2⟩ :=
          @hle.2 (w m) ⟨(w m : H), hle.1 (w m).2⟩ rfl
        have hTwF : T (w m) = F ⟨(w m : H), hleF.1 (w m).2⟩ :=
          @hleF.2 (w m) ⟨(w m : H), hleF.1 (w m).2⟩ rfl
        have hA_eq : ⟪T (w m), (y : H)⟫_ℂ = ⟪(w m : H), A y⟫_ℂ := by
          rw [hTwA]
          exact hsa.isFormalAdjoint ⟨(w m : H), hle.1 (w m).2⟩ y
        have hF_eq : ⟪T (w m), (u : H)⟫_ℂ = ⟪(w m : H), F u⟫_ℂ := by
          rw [hTwF]
          exact hF_sa.isFormalAdjoint ⟨(w m : H), hleF.1 (w m).2⟩ u
        rw [inner_sub_right, inner_add_left, inner_add_left, hA_eq, hF_eq,
          ← inner_add_right, ← inner_add_right, hshift, sub_self]
      rw [hzero] at hconv
      refine hconv.congr fun n ↦ ?_
      rw [inner_add_left, inner_add_right, hsym (w m) (w n)]
    have hE_lim : Tendsto (fun m : ℕ ↦ E (w m)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      have hprod := (Metric.tendsto_nhds.mp hw_cau) (ε / 2) hε2
      rw [Filter.Eventually, Filter.mem_prod_self_iff] at hprod
      rcases hprod with ⟨S, hS_atTop, hS_sub⟩
      rw [Filter.mem_atTop_sets] at hS_atTop
      rcases hS_atTop with ⟨N, hN⟩
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ((sq_nonneg _).trans (hE_nonneg (w m)))]
      by_cases hEm0 : E (w m) = 0
      · rw [hEm0]; exact hε
      · have hEm_pos : 0 < E (w m) :=
          lt_of_le_of_ne ((sq_nonneg _).trans (hE_nonneg (w m))) (Ne.symm hEm0)
        have hlim_n : Tendsto (fun n : ℕ ↦ (⟪(w m : H), T (w n) + (w n : H)⟫_ℂ).re)
            atTop (𝓝 0) :=
          (Complex.continuous_re.tendsto 0).comp (hw_weak m)
        have hev : ∀ᶠ n : ℕ in atTop,
            E (w m) ≤ Real.sqrt (E (w m) * (ε / 2)) +
              (⟪(w m : H), T (w n) + (w n : H)⟫_ℂ).re := by
          filter_upwards [Filter.eventually_ge_atTop N] with n hn
          have hpair : E (w m - w n) < ε / 2 := by
            have hp : dist (E (w m - w n)) 0 < ε / 2 :=
              hS_sub (Set.mk_mem_prod (hN m hm) (hN n hn))
            rwa [Real.dist_eq, sub_zero,
              abs_of_nonneg ((sq_nonneg _).trans (hE_nonneg _))] at hp
          have hcs := norm_sq_shiftedForm_le hsym hbound (w m) (w m - w n)
          have hre_le : (⟪(w m : H), T (w m - w n) + ((w m - w n : T.domain) : H)⟫_ℂ).re ≤
              Real.sqrt (E (w m) * (ε / 2)) := by
            have h1 : (⟪(w m : H), T (w m - w n) + ((w m - w n : T.domain) : H)⟫_ℂ).re ≤
                ‖⟪(w m : H), T (w m - w n) + ((w m - w n : T.domain) : H)⟫_ℂ‖ :=
              Complex.re_le_norm _
            have h2 : ‖⟪(w m : H), T (w m - w n) + ((w m - w n : T.domain) : H)⟫_ℂ‖ ≤
                Real.sqrt (E (w m) * (ε / 2)) := by
              rw [← Real.sqrt_sq (norm_nonneg _)]
              exact Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_left hpair.le hEm_pos.le))
            exact h1.trans h2
          have hsplit : E (w m) =
              (⟪(w m : H), T (w m - w n) + ((w m - w n : T.domain) : H)⟫_ℂ).re +
                (⟪(w m : H), T (w n) + (w n : H)⟫_ℂ).re := by
            have hadd_v : T (w m) + (w m : H) =
                (T (w m - w n) + ((w m - w n : T.domain) : H)) +
                  (T (w n) + (w n : H)) := by
              have hwm : w m = (w m - w n) + w n := (sub_add_cancel (w m) (w n)).symm
              conv_lhs =>
                rw [hwm, LinearPMap.map_add, Submodule.coe_add]
              abel
            have hsum_c : ⟪(w m : H), T (w m) + (w m : H)⟫_ℂ =
                ⟪(w m : H), T (w m - w n) + ((w m - w n : T.domain) : H)⟫_ℂ +
                  ⟪(w m : H), T (w n) + (w n : H)⟫_ℂ := by
              rw [hadd_v, inner_add_right]
            have hre_lhs : (⟪(w m : H), T (w m) + (w m : H)⟫_ℂ).re = E (w m) := by
              dsimp only [E]
              rw [inner_add_right, Complex.add_re]
              have hww : (⟪(w m : H), (w m : H)⟫_ℂ).re = ‖(w m : H)‖ ^ 2 :=
                (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (w m : H)).symm
              rw [hww]
              rfl
            rw [← hre_lhs, hsum_c, Complex.add_re]
          linarith
        have hbound_le : E (w m) ≤ Real.sqrt (E (w m) * (ε / 2)) := by
          have hlim_rhs : Tendsto
              (fun n : ℕ ↦
                Real.sqrt (E (w m) * (ε / 2)) + (⟪(w m : H), T (w n) + (w n : H)⟫_ℂ).re)
              atTop (𝓝 (Real.sqrt (E (w m) * (ε / 2)) + 0)) :=
            tendsto_const_nhds.add hlim_n
          have hle := ge_of_tendsto hlim_rhs hev
          linarith
        have hsq : E (w m) * E (w m) ≤ E (w m) * (ε / 2) := by
          have h := mul_self_le_mul_self hEm_pos.le hbound_le
          rwa [Real.mul_self_sqrt (mul_nonneg hEm_pos.le hε2.le)] at h
        have hle_half : E (w m) ≤ ε / 2 := le_of_mul_le_mul_left hsq hEm_pos
        linarith
    have hnorm_sq_lim : Tendsto (fun m : ℕ ↦ ‖(w m : H)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun m ↦ hE_nonneg (w m)) hE_lim
    have hdiff_sq : Tendsto (fun m : ℕ ↦ ‖(w m : H)‖ ^ 2)
        atTop (𝓝 (‖(y : H) - (u : H)‖ ^ 2)) :=
      hw_lim.norm.pow 2
    have hsq_eq : ‖(y : H) - (u : H)‖ ^ 2 = 0 := tendsto_nhds_unique hdiff_sq hnorm_sq_lim
    have hyu : (y : H) = (u : H) := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq))
    have hAu : A y = F u := add_right_cancel (by rwa [hyu] at hshift)
    exact ⟨u, hyu, hAu⟩
  refine ⟨fun y₀ hy₀ ↦ ?_, fun y u hyu ↦ ?_⟩
  · obtain ⟨u, hyu, -⟩ := hpair ⟨y₀, hy₀⟩
    have hyu' : y₀ = (u : H) := hyu
    exact hyu' ▸ u.2
  · obtain ⟨u', hyu', hAu'⟩ := hpair y
    have hu_eq : u' = u := Subtype.ext (hyu'.symm.trans hyu)
    rw [hAu', hu_eq]

/-- **Friedrichs extension commutes with `scaleInv`**: for `0 < t`, the Friedrichs extension of
`T.scaleInv t` coincides with `(friedrichsExtension T hsym hbound).scaleInv t`. -/
theorem friedrichsExtension_scaleInv [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound 0)
    {t : ℝ} (ht : 0 < t) :
    have hsym_t : (T.scaleInv t).IsFormalAdjoint (T.scaleInv t) := fun x y ↦ by
      let x' : T.domain := ⟨(x : H), x.2⟩
      let y' : T.domain := ⟨(y : H), y.2⟩
      change ⟪((t⁻¹ : ℝ) : ℂ) • T x', (y' : H)⟫_ℂ = ⟪(x' : H), ((t⁻¹ : ℝ) : ℂ) • T y'⟫_ℂ
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hsym x' y']
    have hbound_t : (T.scaleInv t).HasLowerBound 0 := fun x ↦ by
      let x' : T.domain := ⟨(x : H), x.2⟩
      change 0 * ‖(x' : H)‖ ^ 2 ≤ RCLike.re ⟪(x' : H), ((t⁻¹ : ℝ) : ℂ) • T x'⟫_ℂ
      rw [zero_mul, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul]
      have hb := hbound x'
      rw [zero_mul] at hb
      exact mul_nonneg (inv_nonneg.mpr ht.le) hb
    friedrichsExtension (T.scaleInv t) hsym_t hbound_t =
      (friedrichsExtension T hsym hbound).scaleInv t := by
  intro hsym_t hbound_t
  set F := friedrichsExtension T hsym hbound
  symm
  refine eq_friedrichsExtension_of_energyCore (T := T.scaleInv t) (A := F.scaleInv t)
    hd hsym_t hbound_t ?_ ?_ ?_
  · have hleF : T ≤ F := le_friedrichsExtension T hd hsym hbound
    refine ⟨hleF.1, fun x y hxy ↦ ?_⟩
    let x' : T.domain := ⟨(x : H), x.2⟩
    let y' : F.domain := ⟨(y : H), y.2⟩
    change ((t⁻¹ : ℝ) : ℂ) • T x' = ((t⁻¹ : ℝ) : ℂ) • F y'
    exact congrArg (((t⁻¹ : ℝ) : ℂ) • ·) (@hleF.2 x' y' hxy)
  · have hF_sym : F.IsFormalAdjoint F := isFormalAdjoint_friedrichsExtension T hd hsym hbound
    have hFt_sym : (F.scaleInv t).IsFormalAdjoint (F.scaleInv t) := fun x y ↦ by
      let x' : F.domain := ⟨(x : H), x.2⟩
      let y' : F.domain := ⟨(y : H), y.2⟩
      change ⟪((t⁻¹ : ℝ) : ℂ) • F x', (y' : H)⟫_ℂ = ⟪(x' : H), ((t⁻¹ : ℝ) : ℂ) • F y'⟫_ℂ
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hF_sym x' y']
    refine isSelfAdjoint_of_surjective_sub_smul hFt_sym (μ := -t⁻¹) fun z ↦ ?_
    obtain ⟨x, hx⟩ := surjective_friedrichsExtension_sub_smul T hd hsym hbound ((t : ℂ) • z)
    refine ⟨⟨(x : H), x.2⟩, ?_⟩
    change F x - ((0 - 1 : ℝ) : ℂ) • (x : H) = (t : ℂ) • z at hx
    change ((t⁻¹ : ℝ) : ℂ) • F x - ((-t⁻¹ : ℝ) : ℂ) • (x : H) = z
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hmul := congrArg (((t⁻¹ : ℝ) : ℂ) • ·) hx
    simp only [smul_sub, smul_smul, ofReal_inv, inv_mul_cancel₀ htc, one_smul] at hmul
    have hsc : ((-t⁻¹ : ℝ) : ℂ) = (t : ℂ)⁻¹ * ((0 - 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [ofReal_inv, hsc]
    exact hmul
  · intro y
    let y' : F.domain := ⟨(y : H), y.2⟩
    obtain ⟨x, hx_lim, -, hx_cau⟩ :=
      exists_seq_tendsto_energy_friedrichsExtension T hd hsym hbound y'
    let xt : ℕ → (T.scaleInv t).domain := fun n ↦ ⟨(x n : H), (x n).2⟩
    refine ⟨xt, hx_lim, ?_⟩
    have hx_cau' : Tendsto (fun p : ℕ × ℕ ↦
        RCLike.re ⟪((x p.1 - x p.2 : T.domain) : H), T (x p.1 - x p.2)⟫_ℂ +
          ‖((x p.1 - x p.2 : T.domain) : H)‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0) := by
      refine hx_cau.congr fun p ↦ ?_
      ring
    have h1 : Tendsto (fun p : ℕ × ℕ ↦
        RCLike.re ⟪((x p.1 - x p.2 : T.domain) : H), T (x p.1 - x p.2)⟫_ℂ)
        (atTop ×ˢ atTop) (𝓝 0) :=
      squeeze_zero (fun p ↦ by
          have hb := hbound (x p.1 - x p.2); rw [zero_mul] at hb; exact hb)
        (fun p ↦ le_add_of_nonneg_right (sq_nonneg _)) hx_cau'
    have h2 : Tendsto (fun p : ℕ × ℕ ↦ ‖((x p.1 - x p.2 : T.domain) : H)‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun p ↦ le_add_of_nonneg_left (by
          have hb := hbound (x p.1 - x p.2); rw [zero_mul] at hb; exact hb)) hx_cau'
    have hcomb : Tendsto (fun p : ℕ × ℕ ↦
        t⁻¹ * RCLike.re ⟪((x p.1 - x p.2 : T.domain) : H), T (x p.1 - x p.2)⟫_ℂ +
          ‖((x p.1 - x p.2 : T.domain) : H)‖ ^ 2) (atTop ×ˢ atTop) (𝓝 (t⁻¹ * 0 + 0)) :=
      (h1.const_mul t⁻¹).add h2
    norm_num at hcomb
    refine hcomb.congr fun p ↦ ?_
    have hcoe_eq : ((xt p.1 - xt p.2 : (T.scaleInv t).domain) : H) =
        ((x p.1 - x p.2 : T.domain) : H) := rfl
    have hap_eq : (T.scaleInv t) (xt p.1 - xt p.2) =
        ((t⁻¹ : ℝ) : ℂ) • T (x p.1 - x p.2) := rfl
    rw [hcoe_eq, hap_eq, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul,
      Submodule.coe_sub]

/-- **Friedrichs extension commutes with `unitaryConj`**: conjugating a densely defined symmetric
nonnegative operator by a `LinearIsometryEquiv` commutes with `friedrichsExtension`. -/
theorem friedrichsExtension_unitaryConj [CompleteSpace H] [CompleteSpace H']
    (U : H ≃ₗᵢ[ℂ] H') {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hbound : T.HasLowerBound 0) :
    friedrichsExtension (unitaryConj U T) hsym.unitaryConj
      ((hasLowerBound_unitaryConj_iff U T 0).mpr hbound) =
      unitaryConj U (friedrichsExtension T hsym hbound) := by
  set F := friedrichsExtension T hsym hbound
  symm
  refine eq_friedrichsExtension_of_energyCore (T := unitaryConj U T) (A := unitaryConj U F)
    (dense_unitaryConj_domain U T hd) hsym.unitaryConj
    ((hasLowerBound_unitaryConj_iff U T 0).mpr hbound)
    (unitaryConj_le_unitaryConj (le_friedrichsExtension T hd hsym hbound))
    (isSelfAdjoint_unitaryConj (isSelfAdjoint_friedrichsExtension T hd hsym hbound)) ?_
  intro y
  have hy_dom : U.symm (y : H') ∈ F.domain := (mem_unitaryConj_domain_iff (U := U) (A := F)).mp y.2
  obtain ⟨x, hx_lim, -, hx_cau⟩ :=
    exists_seq_tendsto_energy_friedrichsExtension T hd hsym hbound ⟨U.symm (y : H'), hy_dom⟩
  let ux : ℕ → (unitaryConj U T).domain := fun n ↦
    ⟨U (x n : H), map_mem_unitaryConj_domain U T (x n)⟩
  refine ⟨ux, ?_, ?_⟩
  · have hlim := U.continuous.tendsto (U.symm (y : H')) |>.comp hx_lim
    rw [U.apply_symm_apply] at hlim
    exact hlim
  · have hx_cau' : Tendsto (fun p : ℕ × ℕ ↦
        RCLike.re ⟪((x p.1 - x p.2 : T.domain) : H), T (x p.1 - x p.2)⟫_ℂ +
          ‖((x p.1 - x p.2 : T.domain) : H)‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0) := by
      refine hx_cau.congr fun p ↦ ?_
      ring
    refine hx_cau'.congr fun p ↦ ?_
    have hcoe : ((ux p.1 - ux p.2 : (unitaryConj U T).domain) : H') =
        U ((x p.1 - x p.2 : T.domain) : H) := by
      simp [ux]
    have hap : unitaryConj U T (ux p.1 - ux p.2) = U (T (x p.1 - x p.2)) := by
      have hsub : ux p.1 - ux p.2 =
          ⟨U ((x p.1 - x p.2 : T.domain) : H),
            map_mem_unitaryConj_domain U T (x p.1 - x p.2)⟩ :=
        Subtype.ext hcoe
      rw [hsub, unitaryConj_apply_map]
    rw [hcoe, hap, U.inner_map_map, U.norm_map]

end UnitaryAndFriedrichsScaling

end LinearPMap

/-! ### Mellin Gamma-Pole Subtraction Limit and Krein Resolvent Logarithmic-Derivative Limit -/

section AnalyticLimits

/-- Subtracting `A / (4π(s - 1))` from `Γ(s)⁻¹ * (A / (4π(s - 1)))` yields
`A * γ / (4π)` as `s → 1` (`s ≠ 1`), where `γ` is the Euler--Mascheroni constant. -/
theorem Complex.tendsto_inv_Gamma_mul_pole_sub_pole (A : ℝ) :
    Tendsto
      (fun s : ℂ ↦
        (Complex.Gamma s)⁻¹ * ((A : ℂ) / (4 * Real.pi * (s - 1))) -
          (A : ℂ) / (4 * Real.pi * (s - 1)))
      (𝓝[≠] (1 : ℂ))
      (𝓝 ((A * Real.eulerMascheroniConstant / (4 * Real.pi) : ℝ) : ℂ)) := by
  have hd_inv : HasDerivAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹)
      (Real.eulerMascheroniConstant : ℂ) 1 := by
    have h1 := Complex.hasDerivAt_Gamma_one.inv (by rw [Complex.Gamma_one]; exact one_ne_zero)
    refine h1.congr_deriv ?_
    rw [Complex.Gamma_one]
    ring
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd_inv).mul
    (tendsto_const_nhds (x := (A : ℂ) / (4 * Real.pi)))
  have htarget :
      (Real.eulerMascheroniConstant : ℂ) * ((A : ℂ) / (4 * Real.pi)) =
        ((A * Real.eulerMascheroniConstant / (4 * Real.pi) : ℝ) : ℂ) := by
    push_cast; ring
  rw [htarget] at hslope
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [slope_def_field, Complex.Gamma_one, inv_one]
  field_simp [hs_sub, hpi]

/-- **Krein resolvent logarithmic-derivative Laurent limit at `0`**: if `m : ℝ → ℝ` admits the
expansion `m x = -1 / (A * x) + m₀ + x * r x` on a punctured neighborhood of `0` with `0 < A` and
`ContDiffAt ℝ 1 r 0`, then `-deriv (fun y ↦ m y + c) x / (m x + c) - 1 / x` tends to
`A * (c + m₀)` as `x → 0` (`x ≠ 0`). -/
theorem Real.tendsto_neg_logDeriv_pole_add_const {m r : ℝ → ℝ} {A m₀ : ℝ}
    (hA : 0 < A) (hr : ContDiffAt ℝ 1 r 0)
    (hm : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), m x = -1 / (A * x) + m₀ + x * r x) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ -deriv (fun y : ℝ ↦ m y + c) x / (m x + c) - 1 / x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (A * (c + m₀))) := by
  rw [eventually_nhdsWithin_iff] at hm
  obtain ⟨U, hU_eq, hU_open, hU_mem⟩ := _root_.eventually_nhds_iff.mp hm
  obtain ⟨V, hV_diff, hV_open, hV_mem⟩ :=
    _root_.eventually_nhds_iff.mp (hr.eventually (by simp))
  have hcont_r : ContinuousAt r 0 := hr.continuousAt
  have hcont_dr : ContinuousAt (deriv r) 0 := by
    have hf : ContDiffAt ℝ 0 (fderiv ℝ r) 0 := hr.fderiv_right (m := 0) (by simp)
    have hc : ContinuousAt (fun y : ℝ ↦ fderiv ℝ r y 1) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp hf.continuousAt
    refine hc.congr ?_
    filter_upwards [hV_open.mem_nhds hV_mem] with y hyV
    have hd_y := ((hV_diff y hyV).differentiableAt (by simp)).hasDerivAt
    rw [hd_y.hasFDerivAt.fderiv]
    simp
  let num : ℝ → ℝ := fun x ↦ -A * (m₀ + c) - A * x * (2 * r x + x * deriv r x)
  let den : ℝ → ℝ := fun x ↦ -1 + A * (m₀ + c) * x + A * x ^ 2 * r x
  have hnum_tend : Tendsto num (𝓝 0) (𝓝 (-A * (m₀ + c))) := by
    have h1 : ContinuousAt (fun x : ℝ ↦ 2 * r x + x * deriv r x) 0 :=
      (continuousAt_const.mul hcont_r).add (continuousAt_id.mul hcont_dr)
    have h2 : ContinuousAt num 0 :=
      continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul h1)
    simpa [num] using h2.tendsto
  have hden_tend : Tendsto den (𝓝 0) (𝓝 (-1)) := by
    have h2 : ContinuousAt den 0 :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
        ((continuousAt_const.mul (continuousAt_id.pow 2)).mul hcont_r)
    simpa [den] using h2.tendsto
  have hquot : Tendsto (fun x : ℝ ↦ num x / den x) (𝓝[≠] (0 : ℝ)) (𝓝 (A * (c + m₀))) := by
    have hq : Tendsto (fun x : ℝ ↦ num x / den x) (𝓝[≠] (0 : ℝ)) (𝓝 (-A * (m₀ + c) / (-1 : ℝ))) :=
      (hnum_tend.div hden_tend (by norm_num)).mono_left nhdsWithin_le_nhds
    have heq : -A * (m₀ + c) / (-1 : ℝ) = A * (c + m₀) := by ring
    rwa [heq] at hq
  have hden_ne : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), den x ≠ 0 :=
    hden_tend.eventually_ne (by norm_num)
  refine hquot.congr' ?_
  have hW : U ∩ V ∈ 𝓝 (0 : ℝ) := Filter.inter_mem (hU_open.mem_nhds hU_mem)
    (hV_open.mem_nhds hV_mem)
  filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem hW hden_ne), self_mem_nhdsWithin]
    with x ⟨⟨hxU, hxV⟩, hdx⟩ hx0
  have hx0' : x ≠ 0 := hx0
  have hOpen_nhd : IsOpen ((U ∩ V) \ {(0 : ℝ)}) :=
    (hU_open.inter hV_open).sdiff isClosed_singleton
  have hx_mem_open : x ∈ (U ∩ V) \ {(0 : ℝ)} := ⟨⟨hxU, hxV⟩, hx0'⟩
  have hev_m : (fun y : ℝ ↦ m y + c) =ᶠ[𝓝 x]
      (fun y : ℝ ↦ -1 / (A * y) + m₀ + y * r y + c) := by
    filter_upwards [hOpen_nhd.mem_nhds hx_mem_open] with y hy
    rw [hU_eq y hy.1.1 hy.2]
  have hr_diff_x : DifferentiableAt ℝ r x := (hV_diff x hxV).differentiableAt (by simp)
  have hd_rhs : HasDerivAt (fun y : ℝ ↦ -1 / (A * y) + m₀ + y * r y + c)
      (1 / (A * x ^ 2) + (1 * r x + x * deriv r x)) x := by
    have hd1 : HasDerivAt (fun y : ℝ ↦ -1 / (A * y)) (1 / (A * x ^ 2)) x := by
      have hmul : HasDerivAt (fun y : ℝ ↦ A * y) A x := by
        simpa using (hasDerivAt_id x).const_mul A
      have hAx : A * x ≠ 0 := mul_ne_zero hA.ne' hx0'
      have hinv := (hasDerivAt_const x (-1 : ℝ)).div hmul hAx
      refine hinv.congr_deriv ?_
      field_simp [hA.ne', hx0']
      ring
    have hd2 : HasDerivAt (fun y : ℝ ↦ y * r y) (1 * r x + x * deriv r x) x :=
      (hasDerivAt_id x).mul hr_diff_x.hasDerivAt
    simpa using ((hd1.add_const m₀).add hd2).add_const c
  have hderiv_eq : deriv (fun y : ℝ ↦ m y + c) x =
      1 / (A * x ^ 2) + r x + x * deriv r x := by
    rw [hev_m.deriv_eq, hd_rhs.deriv]
    ring
  have hm_x : m x + c = den x / (A * x) := by
    rw [hU_eq x hxU hx0']
    dsimp only [den]
    field_simp [hA.ne', hx0']
    ring
  have hdx' : den x ≠ 0 := hdx
  rw [hderiv_eq, hm_x]
  dsimp only [num]
  field_simp [hA.ne', hx0', hdx']
  ring

end AnalyticLimits

/-! ### Non-Vacuity Witness on `ℂ` -/

namespace LinearPMap

/-- Positive scalar operator `(a : ℂ) • id` on `ℂ` (`0 < a`) admits a meromorphic spectral zeta
continuation agreeing with `(a : ℂ) ^ (-s)` for `s ≠ 1`, yielding `HasRegZetaOne 0 a⁻¹`. -/
theorem hasRegZetaOne_smul_id_complex {a : ℝ} (ha : 0 < a) :
    (((a : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).toPMap ⊤).HasRegZetaOne 0 a⁻¹ := by
  let T : ℂ →ₗ.[ℂ] ℂ := ((a : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).toPMap ⊤
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  let ζ : ℂ → ℂ := fun s ↦ if s = 1 then 0 else (a : ℂ) ^ (-s)
  have hmult_a : T.eigenMultiplicity a = 1 := by
    let e : T.eigenspace a ≃ₗ[ℂ] ℂ :=
      { toFun := Subtype.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun z ↦ ⟨z, ⟨Submodule.mem_top, by simp [T]⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [eigenMultiplicity_def, e.finrank_eq, Module.finrank_self]
  have hmult_ne : ∀ μ : ℝ, μ ≠ a → T.eigenMultiplicity μ = 0 := by
    intro μ hμ
    rw [eigenMultiplicity_def]
    suffices Subsingleton (T.eigenspace μ) by exact Module.finrank_zero_of_subsingleton
    have hz0 : ∀ z : ℂ, z ∈ T.eigenspace μ → z = 0 := by
      intro z hz_mem
      rcases (mem_eigenspace_iff T μ z).mp hz_mem with ⟨_, hz⟩
      have hz' : (a : ℂ) * z = (μ : ℂ) * z := by simpa [T] using hz
      have hsub : ((a - μ : ℝ) : ℂ) * z = 0 := by
        push_cast; linear_combination hz'
      rcases mul_eq_zero.mp hsub with h1 | h2
      · exfalso; exact hμ (sub_eq_zero.mp (ofReal_eq_zero.mp h1)).symm
      · exact h2
    exact Subsingleton.intro fun x y ↦ Subtype.ext ((hz0 x.1 x.2).trans (hz0 y.1 y.2).symm)
  have hcont : T.IsSpectralZetaContinuation ζ := by
    refine ⟨?_, by simp [ζ], 1, fun s hs ↦ ?_⟩
    · intro s hs
      have hcpow : AnalyticAt ℂ (fun w : ℂ ↦ (a : ℂ) ^ (-w)) s := by
        have heq : (fun w : ℂ ↦ (a : ℂ) ^ (-w)) =
            fun w : ℂ ↦ Complex.exp (Complex.log (a : ℂ) * (-w)) := by
          funext w; exact cpow_def_of_ne_zero hac (-w)
        rw [heq]
        exact (analyticAt_const.mul analyticAt_id.neg).cexp
      refine hcpow.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hs] with w hw
      simp [ζ, hw]
    · have hs1 : s ≠ 1 := by
        intro hEq; rw [hEq] at hs; norm_num at hs
      have hzero : ∀ μ : ℝ, μ ≠ a →
          (T.eigenMultiplicity μ : ℂ) * agmonPower μ s = 0 := by
        intro μ hμ
        rw [hmult_ne μ hμ, Nat.cast_zero, zero_mul]
      refine ⟨summable_of_ne_finset_zero (s := {a})
        (fun μ hμ ↦ hzero μ (Finset.notMem_singleton.mp hμ)), ?_⟩
      simp only [ζ, hs1, ↓reduceIte]
      rw [spectralDirichletSeries_def, tsum_eq_single a hzero, hmult_a, Nat.cast_one, one_mul,
        agmonPower_of_pos ha]
  refine ⟨⟨ζ, hcont⟩, ?_⟩
  rw [hcont.spectralZeta_eq]
  have hcont_at : ContinuousAt (fun s : ℂ ↦ (a : ℂ) ^ (-s)) 1 :=
    (continuousAt_const_cpow hac).comp (by fun_prop : ContinuousAt Neg.neg (1 : ℂ))
  have htend : Tendsto (fun s : ℂ ↦ (a : ℂ) ^ (-s)) (𝓝[≠] (1 : ℂ)) (𝓝 ((a⁻¹ : ℝ) : ℂ)) := by
    have h1 : Tendsto (fun s : ℂ ↦ (a : ℂ) ^ (-s)) (𝓝[≠] (1 : ℂ)) (𝓝 ((a : ℂ) ^ (-(1 : ℂ)))) :=
      hcont_at.tendsto.mono_left nhdsWithin_le_nhds
    simpa [cpow_neg_one, ofReal_inv] using h1
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s ≠ 1 := hs
  simp [ζ, hs1]

end LinearPMap
