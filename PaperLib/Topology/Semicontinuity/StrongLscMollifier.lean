module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strongly Lower Semicontinuous Functions and Mollifier Epi-Convergence

Following Ermoliev, Norkin, and Wets (1995), a real-valued function $f : E \to \mathbb{R}$ is
*strongly lower semicontinuous* at $x$ if it is lower semicontinuous at $x$ and $f(x)$ is attained
as the limit of $f(u_k)$ along a sequence $u_k \to x$ of continuity points of $f$. Unlike classical
lower semicontinuity alone—which permits isolated downward spikes invisible to Lebesgue integration—
strong lower semicontinuity ensures that mollifications
$f_\theta(x) = \int_E f(x + z)\,\psi_\theta(z)\,\mathrm{d}z$ epi-converge ($\Gamma$-converge) to
$f$ as $\theta \to 0^+$.

## Main declarations

- `Topology.IsStronglyLowerSemicontinuousAt`, `Topology.IsStronglyLowerSemicontinuousOn`,
  `Topology.IsStronglyLowerSemicontinuous`: strong lower semicontinuity and calculus under
  continuous addition and continuous monotone postcomposition.
- `Topology.IsMollifierFamily`, `Topology.mollifyKernel`, `Topology.mollifyKernel_eq_integral_sub`,
  `Topology.integrable_mul_mollifier_of_bdd`, `Topology.isMollifierFamily_rescaled`: normalized
  mollifier families, mollified averages, translation invariance, and rescaled kernels.
- `Topology.IsMollifierFamily.tendsto_mollifyKernel_of_continuousAt`,
  `Topology.IsMollifierFamily.tendstoGamma_mollifyKernel`,
  `Topology.IsMollifierFamily.iInf_le_liminf_iInf_mollifyKernel_of_isCompact`,
  `Topology.IsMollifierFamily.tendsto_iInf_mollifyKernel_of_isCompact`,
  `Topology.IsMollifierFamily.tendsto_iInf_mollifyKernel_of_compactSpace`: continuity-point
  convergence, Ermoliev--Norkin--Wets $\Gamma$-convergence, and compact infimum convergence.
- `Topology.isStronglyLowerSemicontinuous_indicator_Ioi`,
  `Topology.not_isStronglyLowerSemicontinuousAt_neg_indicator_singleton_zero`: real-line witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace Topology

/-! ### 1. Strong lower semicontinuity on topological spaces -/

section StrongLscDefs
variable {E : Type*} [TopologicalSpace E]

/-- `f : E → ℝ` is **strongly lower semicontinuous at `x`** if it is lower semicontinuous at `x`
and `f x` is the limit of `f (u k)` along a sequence `u k → x` of continuity points of `f`. -/
def IsStronglyLowerSemicontinuousAt (f : E → ℝ) (x : E) : Prop :=
  LowerSemicontinuousAt f x ∧ ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧
    (∀ k : ℕ, ContinuousAt f (u k)) ∧ Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f x))

/-- `f : E → ℝ` is **strongly lower semicontinuous on `s`** if strongly lsc at every `x ∈ s`. -/
def IsStronglyLowerSemicontinuousOn (f : E → ℝ) (s : Set E) : Prop :=
  ∀ x ∈ s, IsStronglyLowerSemicontinuousAt f x

/-- `f : E → ℝ` is **strongly lower semicontinuous** if strongly lsc at every `x : E`. -/
def IsStronglyLowerSemicontinuous (f : E → ℝ) : Prop := ∀ x : E, IsStronglyLowerSemicontinuousAt f x

/-- Definitional unfolding of `IsStronglyLowerSemicontinuousAt`. -/
theorem isStronglyLowerSemicontinuousAt_def (f : E → ℝ) (x : E) :
    IsStronglyLowerSemicontinuousAt f x = (LowerSemicontinuousAt f x ∧ ∃ u : ℕ → E,
      Tendsto u atTop (𝓝 x) ∧ (∀ k : ℕ, ContinuousAt f (u k)) ∧
      Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f x))) := rfl

/-- Definitional unfolding of `IsStronglyLowerSemicontinuousOn`. -/
theorem isStronglyLowerSemicontinuousOn_def (f : E → ℝ) (s : Set E) :
    IsStronglyLowerSemicontinuousOn f s = ∀ x ∈ s, IsStronglyLowerSemicontinuousAt f x := rfl

/-- Definitional unfolding of `IsStronglyLowerSemicontinuous`. -/
theorem isStronglyLowerSemicontinuous_def (f : E → ℝ) :
    IsStronglyLowerSemicontinuous f = ∀ x : E, IsStronglyLowerSemicontinuousAt f x := rfl

/-- Characterization of `IsStronglyLowerSemicontinuousAt`. -/
@[simp low, grind =] theorem isStronglyLowerSemicontinuousAt_iff {f : E → ℝ} {x : E} :
    IsStronglyLowerSemicontinuousAt f x ↔ LowerSemicontinuousAt f x ∧ ∃ u : ℕ → E,
      Tendsto u atTop (𝓝 x) ∧ (∀ k : ℕ, ContinuousAt f (u k)) ∧
      Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f x)) := Iff.rfl

/-- Characterization of `IsStronglyLowerSemicontinuousOn`. -/
@[simp low, grind =] theorem isStronglyLowerSemicontinuousOn_iff {f : E → ℝ} {s : Set E} :
    IsStronglyLowerSemicontinuousOn f s ↔ ∀ x ∈ s, IsStronglyLowerSemicontinuousAt f x := Iff.rfl

/-- Characterization of `IsStronglyLowerSemicontinuous`. -/
@[simp low, grind =] theorem isStronglyLowerSemicontinuous_iff {f : E → ℝ} :
    IsStronglyLowerSemicontinuous f ↔ ∀ x : E, IsStronglyLowerSemicontinuousAt f x := Iff.rfl

/-- Global strong lower semicontinuity equals pointwise strong lower semicontinuity. -/
theorem isStronglyLowerSemicontinuous_iff_forall {f : E → ℝ} :
    IsStronglyLowerSemicontinuous f ↔ ∀ x : E, IsStronglyLowerSemicontinuousAt f x := Iff.rfl

/-- Strong lower semicontinuity at `x` implies classical lower semicontinuity at `x`. -/
theorem IsStronglyLowerSemicontinuousAt.lowerSemicontinuousAt {f : E → ℝ} {x : E}
    (hf : IsStronglyLowerSemicontinuousAt f x) : LowerSemicontinuousAt f x := hf.1

/-- Strong lower semicontinuity on `s` implies classical lower semicontinuity on `s`. -/
theorem IsStronglyLowerSemicontinuousOn.lowerSemicontinuousOn {f : E → ℝ} {s : Set E}
    (hf : IsStronglyLowerSemicontinuousOn f s) : LowerSemicontinuousOn f s :=
  fun x hx ↦ (hf x hx).lowerSemicontinuousAt.lowerSemicontinuousWithinAt s

/-- Global strong lower semicontinuity implies global classical lower semicontinuity. -/
theorem IsStronglyLowerSemicontinuous.lowerSemicontinuous {f : E → ℝ}
    (hf : IsStronglyLowerSemicontinuous f) : LowerSemicontinuous f :=
  fun x ↦ (hf x).lowerSemicontinuousAt

/-- Global strong lower semicontinuity implies pointwise strong lower semicontinuity. -/
theorem IsStronglyLowerSemicontinuous.isStronglyLowerSemicontinuousAt {f : E → ℝ}
    (hf : IsStronglyLowerSemicontinuous f) (x : E) : IsStronglyLowerSemicontinuousAt f x := hf x

/-- Global strong lower semicontinuity implies strong lower semicontinuity on `s`. -/
theorem IsStronglyLowerSemicontinuous.isStronglyLowerSemicontinuousOn {f : E → ℝ}
    (hf : IsStronglyLowerSemicontinuous f) (s : Set E) : IsStronglyLowerSemicontinuousOn f s :=
  fun x _ ↦ hf x

/-- Monotonicity of `IsStronglyLowerSemicontinuousOn` under subset inclusion. -/
theorem IsStronglyLowerSemicontinuousOn.mono {f : E → ℝ} {s t : Set E}
    (hf : IsStronglyLowerSemicontinuousOn f s) (hts : t ⊆ s) :
    IsStronglyLowerSemicontinuousOn f t := fun x hx ↦ hf x (hts hx)

/-- Strong lower semicontinuity on `Set.univ` equals global strong lower semicontinuity. -/
@[simp] theorem isStronglyLowerSemicontinuousOn_univ_iff {f : E → ℝ} :
    IsStronglyLowerSemicontinuousOn f Set.univ ↔ IsStronglyLowerSemicontinuous f := by
  simp only [isStronglyLowerSemicontinuousOn_iff, mem_univ, forall_const]; rfl

/-- Every function continuous at `x` is strongly lower semicontinuous at `x`. -/
theorem IsStronglyLowerSemicontinuousAt.of_continuousAt {f : E → ℝ} {x : E}
    (hf : ContinuousAt f x) : IsStronglyLowerSemicontinuousAt f x :=
  ⟨hf.lowerSemicontinuousAt, ⟨fun _ ↦ x, tendsto_const_nhds, fun _ ↦ hf, tendsto_const_nhds⟩⟩

/-- Every globally continuous function is strongly lower semicontinuous. -/
theorem IsStronglyLowerSemicontinuous.of_continuous {f : E → ℝ} (hf : Continuous f) :
    IsStronglyLowerSemicontinuous f :=
  fun _ ↦ IsStronglyLowerSemicontinuousAt.of_continuousAt hf.continuousAt

/-- Constant functions are strongly lower semicontinuous at any point `x`. -/
theorem isStronglyLowerSemicontinuousAt_const {c : ℝ} {x : E} :
    IsStronglyLowerSemicontinuousAt (fun _ : E ↦ c) x :=
  IsStronglyLowerSemicontinuousAt.of_continuousAt continuousAt_const

/-- Constant functions are strongly lower semicontinuous on any subset `s`. -/
theorem isStronglyLowerSemicontinuousOn_const {c : ℝ} {s : Set E} :
    IsStronglyLowerSemicontinuousOn (fun _ : E ↦ c) s :=
  fun _ _ ↦ isStronglyLowerSemicontinuousAt_const

/-- Constant functions are globally strongly lower semicontinuous. -/
theorem isStronglyLowerSemicontinuous_const {c : ℝ} :
    IsStronglyLowerSemicontinuous (fun _ : E ↦ c) := fun _ ↦ isStronglyLowerSemicontinuousAt_const

/-- Adding a function continuous on a neighborhood of `x` preserves strong lsc at `x`. -/
theorem IsStronglyLowerSemicontinuousAt.add_eventually_continuousAt {f g : E → ℝ} {x : E}
    (hf : IsStronglyLowerSemicontinuousAt f x) (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y) :
    IsStronglyLowerSemicontinuousAt (fun z ↦ f z + g z) x := by
  have hgx : ContinuousAt g x := mem_of_mem_nhds hg
  obtain ⟨u, hu_lim, hu_cont, hfu_lim⟩ := hf.2
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hu_lim.eventually hg)
  exact ⟨hf.1.add hgx.lowerSemicontinuousAt, fun k ↦ u (k + K),
    hu_lim.comp (tendsto_add_atTop_nat K),
    fun k ↦ (hu_cont (k + K)).add (hK (k + K) (Nat.le_add_left K k)),
    (hfu_lim.comp (tendsto_add_atTop_nat K)).add
      ((hgx.tendsto.comp hu_lim).comp (tendsto_add_atTop_nat K))⟩

/-- Adding a globally continuous function preserves strong lower semicontinuity at `x`. -/
theorem IsStronglyLowerSemicontinuousAt.add_continuous {f g : E → ℝ} {x : E}
    (hf : IsStronglyLowerSemicontinuousAt f x) (hg : Continuous g) :
    IsStronglyLowerSemicontinuousAt (fun z ↦ f z + g z) x :=
  hf.add_eventually_continuousAt (Eventually.of_forall fun _ ↦ hg.continuousAt)

/-- Adding a globally continuous function preserves strong lower semicontinuity on `s`. -/
theorem IsStronglyLowerSemicontinuousOn.add_continuous {f g : E → ℝ} {s : Set E}
    (hf : IsStronglyLowerSemicontinuousOn f s) (hg : Continuous g) :
    IsStronglyLowerSemicontinuousOn (fun z ↦ f z + g z) s := fun x hx ↦ (hf x hx).add_continuous hg

/-- Adding a globally continuous function preserves global strong lower semicontinuity. -/
theorem IsStronglyLowerSemicontinuous.add_continuous {f g : E → ℝ}
    (hf : IsStronglyLowerSemicontinuous f) (hg : Continuous g) :
    IsStronglyLowerSemicontinuous (fun z ↦ f z + g z) := fun x ↦ (hf x).add_continuous hg

/-- Postcomposing a strongly lower semicontinuous function at `x` with a continuous monotone map
`φ : ℝ → ℝ` preserves strong lower semicontinuity at `x`. -/
theorem IsStronglyLowerSemicontinuousAt.comp_continuous_monotone {f : E → ℝ} {φ : ℝ → ℝ} {x : E}
    (hf : IsStronglyLowerSemicontinuousAt f x) (hφ_cont : Continuous φ) (hφ_mono : Monotone φ) :
    IsStronglyLowerSemicontinuousAt (φ ∘ f) x := by
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · obtain ⟨δ, _, hδ⟩ := Metric.mem_nhds_iff.mp (hφ_cont.continuousAt.eventually (lt_mem_nhds hc))
    filter_upwards [hf.1 (f x - δ / 2) (by linarith)] with y hy
    rcases le_or_gt (f y) (f x) with hyx | hxy
    · exact hδ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    · exact hc.trans_le (hφ_mono hxy.le)
  · obtain ⟨u, hu_lim, hu_cont, hfu_lim⟩ := hf.2
    exact ⟨u, hu_lim, fun k ↦ hφ_cont.continuousAt.comp (hu_cont k),
      (hφ_cont.tendsto (f x)).comp hfu_lim⟩

/-- Postcomposing with continuous monotone `φ : ℝ → ℝ` preserves strong lsc on `s`. -/
theorem IsStronglyLowerSemicontinuousOn.comp_continuous_monotone {f : E → ℝ} {φ : ℝ → ℝ}
    {s : Set E} (hf : IsStronglyLowerSemicontinuousOn f s) (hφ_cont : Continuous φ)
    (hφ_mono : Monotone φ) : IsStronglyLowerSemicontinuousOn (φ ∘ f) s :=
  fun x hx ↦ (hf x hx).comp_continuous_monotone hφ_cont hφ_mono

/-- Postcomposing with continuous monotone `φ : ℝ → ℝ` preserves global strong lsc. -/
theorem IsStronglyLowerSemicontinuous.comp_continuous_monotone {f : E → ℝ} {φ : ℝ → ℝ}
    (hf : IsStronglyLowerSemicontinuous f) (hφ_cont : Continuous φ) (hφ_mono : Monotone φ) :
    IsStronglyLowerSemicontinuous (φ ∘ f) :=
  fun x ↦ (hf x).comp_continuous_monotone hφ_cont hφ_mono
end StrongLscDefs

/-! ### 2. Normalized mollifier families and rescaled kernels -/

section MollifierDefs
variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]

/-- `{ψ θ : E → ℝ}` (`θ > 0`) is a **normalized mollifier family** on `E` if each `ψ θ` (`θ > 0`)
is nonnegative and integrable with integral `1` and ball masses `→ 1` as `θ → 0⁺`. -/
def IsMollifierFamily (ψ : ℝ → E → ℝ) : Prop :=
  (∀ θ : ℝ, 0 < θ → ∀ z : E, 0 ≤ ψ θ z) ∧ (∀ θ : ℝ, 0 < θ → Integrable (ψ θ)) ∧
  (∀ θ : ℝ, 0 < θ → ∫ z : E, ψ θ z = 1) ∧
  (∀ ε : ℝ, 0 < ε →
    Tendsto (fun θ : ℝ ↦ ∫ z in Metric.closedBall (0 : E) ε, ψ θ z) (𝓝[>] 0) (𝓝 1))

/-- Definitional unfolding of `IsMollifierFamily`. -/
theorem isMollifierFamily_def (ψ : ℝ → E → ℝ) : IsMollifierFamily ψ =
    ((∀ θ : ℝ, 0 < θ → ∀ z : E, 0 ≤ ψ θ z) ∧ (∀ θ : ℝ, 0 < θ → Integrable (ψ θ)) ∧
     (∀ θ : ℝ, 0 < θ → ∫ z : E, ψ θ z = 1) ∧ (∀ ε : ℝ, 0 < ε →
       Tendsto (fun θ : ℝ ↦ ∫ z in Metric.closedBall (0 : E) ε, ψ θ z) (𝓝[>] 0) (𝓝 1))) := rfl

/-- Characterization of `IsMollifierFamily`. -/
@[simp low, grind =] theorem isMollifierFamily_iff {ψ : ℝ → E → ℝ} : IsMollifierFamily ψ ↔
    (∀ θ : ℝ, 0 < θ → ∀ z : E, 0 ≤ ψ θ z) ∧ (∀ θ : ℝ, 0 < θ → Integrable (ψ θ)) ∧
    (∀ θ : ℝ, 0 < θ → ∫ z : E, ψ θ z = 1) ∧ (∀ ε : ℝ, 0 < ε →
      Tendsto (fun θ : ℝ ↦ ∫ z in Metric.closedBall (0 : E) ε, ψ θ z) (𝓝[>] 0) (𝓝 1)) := Iff.rfl

/-- Nonnegativity of `ψ θ` for `θ > 0` in a normalized mollifier family. -/
theorem IsMollifierFamily.nonneg {ψ : ℝ → E → ℝ} (hψ : IsMollifierFamily ψ) {θ : ℝ}
    (hθ : 0 < θ) (z : E) : 0 ≤ ψ θ z := hψ.1 θ hθ z

/-- Integrability of `ψ θ` for `θ > 0` in a normalized mollifier family. -/
theorem IsMollifierFamily.integrable {ψ : ℝ → E → ℝ} (hψ : IsMollifierFamily ψ) {θ : ℝ}
    (hθ : 0 < θ) : Integrable (ψ θ) := hψ.2.1 θ hθ

/-- Unit total integral `∫ z, ψ θ z = 1` for `θ > 0` in a normalized mollifier family. -/
theorem IsMollifierFamily.integral_eq_one {ψ : ℝ → E → ℝ} (hψ : IsMollifierFamily ψ) {θ : ℝ}
    (hθ : 0 < θ) : ∫ z : E, ψ θ z = 1 := hψ.2.2.1 θ hθ

/-- Concentration of mass in `Metric.closedBall (0 : E) ε` as `θ → 0⁺`. -/
theorem IsMollifierFamily.tendsto_closedBall {ψ : ℝ → E → ℝ} (hψ : IsMollifierFamily ψ) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun θ ↦ ∫ z in Metric.closedBall (0 : E) ε, ψ θ z) (𝓝[>] 0) (𝓝 1) :=
  hψ.2.2.2 ε hε

/-- Tail mass outside `Metric.closedBall (0 : E) ε` vanishes as `θ → 0⁺`. -/
theorem IsMollifierFamily.tendsto_compl_closedBall_zero [BorelSpace E] {ψ : ℝ → E → ℝ}
    (hψ : IsMollifierFamily ψ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun θ ↦ ∫ z in (Metric.closedBall (0 : E) ε)ᶜ, ψ θ z) (𝓝[>] 0) (𝓝 0) := by
  have hsub : Tendsto (fun θ ↦ 1 - ∫ z in Metric.closedBall (0 : E) ε, ψ θ z)
      (𝓝[>] 0) (𝓝 (1 - 1)) := tendsto_const_nhds.sub (hψ.tendsto_closedBall hε)
  rw [sub_self] at hsub; refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  have hsplit := integral_add_compl (measurableSet_closedBall (x := (0 : E)) (ε := ε))
    (hψ.integrable hθ)
  rw [hψ.integral_eq_one hθ] at hsplit; linarith
end MollifierDefs

section MollifyKernel
variable {E : Type*} [Add E] [MeasureSpace E]

/-- The **mollified average** `mollifyKernel f ψ θ x = ∫ z, f (x + z) * ψ θ z`. -/
noncomputable def mollifyKernel (f : E → ℝ) (ψ : ℝ → E → ℝ) (θ : ℝ) (x : E) : ℝ :=
  ∫ z : E, f (x + z) * ψ θ z

/-- Definitional unfolding of `mollifyKernel`. -/
theorem mollifyKernel_def (f : E → ℝ) (ψ : ℝ → E → ℝ) (θ : ℝ) :
    mollifyKernel f ψ θ = fun x : E ↦ ∫ z : E, f (x + z) * ψ θ z := rfl

/-- Pointwise evaluation of `mollifyKernel`. -/
@[simp, grind =] theorem mollifyKernel_apply (f : E → ℝ) (ψ : ℝ → E → ℝ) (θ : ℝ) (x : E) :
    mollifyKernel f ψ θ x = ∫ z : E, f (x + z) * ψ θ z := rfl
end MollifyKernel

section MollifierCalculus

/-- Translation invariance gives `mollifyKernel f ψ θ x = ∫ z, f z * ψ θ (z - x)`. -/
theorem mollifyKernel_eq_integral_sub {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (f : E → ℝ) (ψ : ℝ → E → ℝ) (θ : ℝ) (x : E) :
    mollifyKernel f ψ θ x = ∫ z : E, f z * ψ θ (z - x) := by
  rw [mollifyKernel_apply, ← integral_add_left_eq_self (fun z ↦ f (x + z) * ψ θ z) (-x)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    dsimp only; rw [add_neg_cancel_left, neg_add_eq_sub])

/-- A measurable globally bounded function `f` has integrable product `z ↦ f (x + z) * ψ θ z`
against any normalized mollifier family `ψ` at scale `θ > 0`. -/
theorem integrable_mul_mollifier_of_bdd {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] {f : E → ℝ} {ψ : ℝ → E → ℝ} (hψ : IsMollifierFamily ψ) {θ : ℝ} (hθ : 0 < θ)
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ z : E, |f z| ≤ M) (x : E) :
    Integrable (fun z : E ↦ f (x + z) * ψ θ z) := by
  obtain ⟨M, hM⟩ := hf_bdd
  refine (hψ.integrable hθ).bdd_mul (c := M)
    (hf_meas.comp (measurable_const_add x)).aestronglyMeasurable ?_
  filter_upwards with z; simpa only [Real.norm_eq_abs] using hM (x + z)

/-- Rescaling a nonnegative integrable function `φ : E → ℝ` with `∫ z, φ z = 1` by
`θ ↦ z ↦ (θ ^ Module.finrank ℝ E)⁻¹ * φ (θ⁻¹ • z)` produces a normalized mollifier family. -/
theorem isMollifierFamily_rescaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {φ : E → ℝ}
    (hφ_nonneg : ∀ z : E, 0 ≤ φ z) (hφ_int : Integrable φ) (hφ_one : ∫ z : E, φ z = 1) :
    IsMollifierFamily (fun θ : ℝ ↦ fun z : E ↦ (θ ^ Module.finrank ℝ E)⁻¹ * φ (θ⁻¹ • z)) := by
  refine ⟨fun θ hθ z ↦ mul_nonneg (inv_nonneg.mpr (pow_nonneg hθ.le _)) (hφ_nonneg _),
    fun θ hθ ↦ (hφ_int.comp_smul (inv_ne_zero hθ.ne')).const_mul _, fun θ hθ ↦ ?_,
    fun ε hε ↦ ?_⟩
  · rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume φ hθ.le,
      smul_eq_mul, hφ_one, mul_one, inv_mul_cancel₀ (pow_pos hθ _).ne']
  · have hcov : Tendsto (fun R : ℝ ↦ ∫ z in Metric.closedBall (0 : E) R, φ z) atTop (𝓝 1) := by
      rw [← hφ_one]
      exact (aecover_closedBall tendsto_id).integral_tendsto_of_countably_generated hφ_int
    have hrad : Tendsto (fun θ : ℝ ↦ ε / θ) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using Tendsto.const_mul_atTop hε tendsto_inv_nhdsGT_zero
    refine (hcov.comp hrad).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    rw [Function.comp_apply, integral_const_mul,
      Measure.setIntegral_comp_smul_of_pos volume φ (Metric.closedBall 0 ε) (inv_pos.mpr hθ),
      smul_eq_mul, ← mul_assoc, inv_pow, inv_inv, inv_mul_cancel₀ (pow_pos hθ _).ne', one_mul,
      smul_closedBall θ⁻¹ (0 : E) hε.le, smul_zero,
      Real.norm_of_nonneg (inv_pos.mpr hθ).le, inv_mul_eq_div]

/-- Real-exponent form of `isMollifierFamily_rescaled` using `θ ^ (-(Module.finrank ℝ E : ℝ))`. -/
theorem isMollifierFamily_rescaled_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {φ : E → ℝ}
    (hφ_nonneg : ∀ z : E, 0 ≤ φ z) (hφ_int : Integrable φ) (hφ_one : ∫ z : E, φ z = 1) :
    IsMollifierFamily (fun θ : ℝ ↦ fun z : E ↦ θ ^ (-(Module.finrank ℝ E : ℝ)) * φ (θ⁻¹ • z)) := by
  have hbase := isMollifierFamily_rescaled hφ_nonneg hφ_int hφ_one
  have heq : ∀ θ : ℝ, 0 < θ → ∀ z : E, θ ^ (-(Module.finrank ℝ E : ℝ)) * φ (θ⁻¹ • z) =
      (θ ^ Module.finrank ℝ E)⁻¹ * φ (θ⁻¹ • z) := fun θ hθ z ↦ by
    rw [Real.rpow_neg hθ.le, Real.rpow_natCast]
  refine ⟨fun θ hθ z ↦ by dsimp only; rw [heq θ hθ z]; exact hbase.nonneg hθ z,
    fun θ hθ ↦ (hbase.integrable hθ).congr (ae_of_all _ fun z ↦ (heq θ hθ z).symm),
    fun θ hθ ↦ by
      rw [← hbase.integral_eq_one hθ]; exact integral_congr_ae (ae_of_all _ fun z ↦ heq θ hθ z),
    fun ε hε ↦ (hbase.tendsto_closedBall hε).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  exact setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ (heq θ hθ z).symm

end MollifierCalculus

/-! ### 3. Pointwise convergence, Ermoliev--Norkin--Wets Γ-convergence, and compact infima -/

section MollifierConvergence
variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]

/-- At every point `x` of continuity of a measurable globally bounded function `f`, the mollified
averages `mollifyKernel f ψ θ x` converge to `f x` as `θ → 0⁺`. -/
theorem IsMollifierFamily.tendsto_mollifyKernel_of_continuousAt {f : E → ℝ} {ψ : ℝ → E → ℝ}
    (hψ : IsMollifierFamily ψ) (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ z : E, |f z| ≤ M)
    {x : E} (hfx : ContinuousAt f x) :
    Tendsto (fun θ : ℝ ↦ mollifyKernel f ψ θ x) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨M, hM⟩ := hf_bdd; rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hfx (δ / 2) (half_pos hδ)
  set ε : ℝ := r / 2; have hε : 0 < ε := half_pos hr_pos
  have hbound_lim : Tendsto (fun θ : ℝ ↦ (δ / 2) * (∫ z in Metric.closedBall (0 : E) ε, ψ θ z) +
      (2 * M) * (∫ z in (Metric.closedBall (0 : E) ε)ᶜ, ψ θ z))
      (𝓝[>] 0) (𝓝 ((δ / 2) * 1 + (2 * M) * 0)) :=
    (tendsto_const_nhds.mul (hψ.tendsto_closedBall hε)).add
      (tendsto_const_nhds.mul (hψ.tendsto_compl_closedBall_zero hε))
  rw [mul_one, mul_zero, add_zero] at hbound_lim
  filter_upwards [self_mem_nhdsWithin,
    hbound_lim.eventually (gt_mem_nhds (half_lt_self hδ))] with θ (hθ : 0 < θ) hθ_lt
  have hint_f := integrable_mul_mollifier_of_bdd hψ hθ hf_meas ⟨M, hM⟩ x
  have hint_c : Integrable (fun z : E ↦ f x * ψ θ z) := (hψ.integrable hθ).const_mul (f x)
  have hint_diff : Integrable (fun z : E ↦ (f (x + z) - f x) * ψ θ z) :=
    (hint_f.sub hint_c).congr (ae_of_all _ fun z ↦ by simp only [Pi.sub_apply, sub_mul])
  have hdiff_eq : mollifyKernel f ψ θ x - f x = ∫ z : E, (f (x + z) - f x) * ψ θ z := by
    have hc : f x = ∫ z : E, f x * ψ θ z := by
      rw [integral_const_mul, hψ.integral_eq_one hθ, mul_one]
    conv_lhs => rw [mollifyKernel_apply, hc, ← integral_sub hint_f hint_c]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring)
  have hball_int : ∫ z in Metric.closedBall (0 : E) ε, |(f (x + z) - f x) * ψ θ z| ≤
      ∫ z in Metric.closedBall (0 : E) ε, (δ / 2) * ψ θ z := by
    refine setIntegral_mono_on hint_diff.abs.integrableOn
      ((hψ.integrable hθ).const_mul (δ / 2)).integrableOn measurableSet_closedBall fun z hz ↦ ?_
    rw [abs_mul, abs_of_nonneg (hψ.nonneg hθ z)]
    refine mul_le_mul_of_nonneg_right (hr ?_).le (hψ.nonneg hθ z)
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hz).trans_lt (half_lt_self hr_pos)
  have hcompl_int : ∫ z in (Metric.closedBall (0 : E) ε)ᶜ, |(f (x + z) - f x) * ψ θ z| ≤
      ∫ z in (Metric.closedBall (0 : E) ε)ᶜ, (2 * M) * ψ θ z := by
    refine setIntegral_mono_on hint_diff.abs.integrableOn
      ((hψ.integrable hθ).const_mul (2 * M)).integrableOn
      measurableSet_closedBall.compl fun z _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (hψ.nonneg hθ z)]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_sub (f (x + z)) (f x), hM (x + z), hM x])
      (hψ.nonneg hθ z)
  have hnorm_le : dist (mollifyKernel f ψ θ x) (f x) ≤
      (δ / 2) * (∫ z in Metric.closedBall (0 : E) ε, ψ θ z) +
        (2 * M) * (∫ z in (Metric.closedBall (0 : E) ε)ᶜ, ψ θ z) := by
    rw [Real.dist_eq, hdiff_eq]
    calc |∫ z : E, (f (x + z) - f x) * ψ θ z|
        ≤ ∫ z : E, |(f (x + z) - f x) * ψ θ z| := abs_integral_le_integral_abs
      _ = (∫ z in Metric.closedBall (0 : E) ε, |(f (x + z) - f x) * ψ θ z|) +
            (∫ z in (Metric.closedBall (0 : E) ε)ᶜ, |(f (x + z) - f x) * ψ θ z|) :=
          (integral_add_compl measurableSet_closedBall hint_diff.abs).symm
      _ ≤ (δ / 2) * (∫ z in Metric.closedBall (0 : E) ε, ψ θ z) +
            (2 * M) * (∫ z in (Metric.closedBall (0 : E) ε)ᶜ, ψ θ z) := by
          rw [← integral_const_mul, ← integral_const_mul]; exact add_le_add hball_int hcompl_int
  exact hnorm_le.trans_lt hθ_lt

/-- Convenience version of `tendsto_mollifyKernel_of_continuousAt` deriving Borel measurability
from `LowerSemicontinuous f`. -/
theorem IsMollifierFamily.tendsto_mollifyKernel_of_lowerSemicontinuous {f : E → ℝ} {ψ : ℝ → E → ℝ}
    (hψ : IsMollifierFamily ψ) (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : ∃ M : ℝ, ∀ z : E, |f z| ≤ M) {x : E} (hfx : ContinuousAt f x) :
    Tendsto (fun θ : ℝ ↦ mollifyKernel f ψ θ x) (𝓝[>] 0) (𝓝 (f x)) :=
  hψ.tendsto_mollifyKernel_of_continuousAt hf_lsc.measurable hf_bdd hfx

private lemma le_liminf_mollifyKernel {f : E → ℝ} {ψ : ℝ → E → ℝ} (hψ : IsMollifierFamily ψ)
    (hf_lsc : LowerSemicontinuous f) (hf_bdd : ∃ M : ℝ, ∀ z : E, |f z| ≤ M)
    {θ : ℕ → ℝ} (hθ_pos : ∀ ν : ℕ, 0 < θ ν) (hθ_lim : Tendsto θ atTop (𝓝 0))
    {x : E} {u : ℕ → E} (hu : Tendsto u atTop (𝓝 x)) :
    (f x : EReal) ≤ Filter.liminf (fun ν : ℕ ↦ (mollifyKernel f ψ (θ ν) (u ν) : EReal)) atTop := by
  obtain ⟨M, hM⟩ := hf_bdd; have hf_meas : Measurable f := hf_lsc.measurable
  have hθ_gt : Tendsto θ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_lim (Eventually.of_forall hθ_pos)
  have hdelta : ∀ δ : ℝ, 0 < δ → ((f x - δ : ℝ) : EReal) ≤
      Filter.liminf (fun ν : ℕ ↦ (mollifyKernel f ψ (θ ν) (u ν) : EReal)) atTop := by
    intro δ hδ
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hf_lsc x (f x - δ / 2) (by linarith))
    set ε : ℝ := r / 3; have hε : 0 < ε := by positivity
    have hrhs_lim : Tendsto (fun ν : ℕ ↦
        (f x - δ / 2) * (∫ z in Metric.closedBall (0 : E) ε, ψ (θ ν) z) +
          (-M) * (∫ z in (Metric.closedBall (0 : E) ε)ᶜ, ψ (θ ν) z))
        atTop (𝓝 ((f x - δ / 2) * 1 + (-M) * 0)) :=
      ((tendsto_const_nhds.mul ((hψ.tendsto_closedBall hε).comp hθ_gt)).add
        (tendsto_const_nhds.mul ((hψ.tendsto_compl_closedBall_zero hε).comp hθ_gt)))
    rw [mul_one, mul_zero, add_zero] at hrhs_lim
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hrhs_lim.eventually (lt_mem_nhds (a := f x - δ) (by linarith)),
      hu.eventually (Metric.ball_mem_nhds x hε)] with ν hν_rhs hν_u
    have hint_nu := integrable_mul_mollifier_of_bdd hψ (hθ_pos ν) hf_meas ⟨M, hM⟩ (u ν)
    have hball : ∫ z in Metric.closedBall (0 : E) ε, (f x - δ / 2) * ψ (θ ν) z ≤
        ∫ z in Metric.closedBall (0 : E) ε, f (u ν + z) * ψ (θ ν) z := by
      refine setIntegral_mono_on ((hψ.integrable (hθ_pos ν)).const_mul (f x - δ / 2)).integrableOn
        hint_nu.integrableOn measurableSet_closedBall
        fun z hz ↦ mul_le_mul_of_nonneg_right (hr ?_).le (hψ.nonneg (hθ_pos ν) z)
      calc dist (u ν + z) x ≤ dist (u ν + z) (u ν) + dist (u ν) x := dist_triangle _ _ _
        _ = ‖z‖ + dist (u ν) x := by rw [dist_eq_norm, add_sub_cancel_left]
        _ < ε + ε := add_lt_add_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hν_u
        _ < r := by simp only [ε]; linarith
    have hcompl : ∫ z in (Metric.closedBall (0 : E) ε)ᶜ, (-M) * ψ (θ ν) z ≤
        ∫ z in (Metric.closedBall (0 : E) ε)ᶜ, f (u ν + z) * ψ (θ ν) z :=
      setIntegral_mono_on ((hψ.integrable (hθ_pos ν)).const_mul (-M)).integrableOn
        hint_nu.integrableOn measurableSet_closedBall.compl fun z _ ↦
        mul_le_mul_of_nonneg_right (by linarith [(neg_le_abs (f (u ν + z))).trans (hM (u ν + z))])
          (hψ.nonneg (hθ_pos ν) z)
    have hcomb := add_le_add hball hcompl
    rw [integral_const_mul, integral_const_mul,
      integral_add_compl (measurableSet_closedBall (x := (0 : E)) (ε := ε)) hint_nu,
      ← mollifyKernel_apply] at hcomb
    exact EReal.coe_le_coe_iff.mpr (hν_rhs.le.trans hcomb)
  by_contra! hlt; obtain ⟨t, hlt', htf⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have htx : t < f x := EReal.coe_lt_coe_iff.mp htf
  have h3 : f x - (f x - t) / 2 ≤ t :=
    EReal.coe_le_coe_iff.mp ((hdelta ((f x - t) / 2) (by linarith)).trans hlt'.le)
  linarith

private lemma recovery_mollifyKernel {f : E → ℝ} {ψ : ℝ → E → ℝ} (hψ : IsMollifierFamily ψ)
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ z : E, |f z| ≤ M)
    {θ : ℕ → ℝ} (hθ_pos : ∀ ν : ℕ, 0 < θ ν) (hθ_lim : Tendsto θ atTop (𝓝 0))
    {x : E} {u : ℕ → E} (hu_cont : ∀ k : ℕ, ContinuousAt f (u k))
    (hfu_lim : Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f x))) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧
      Tendsto (fun ν : ℕ ↦ mollifyKernel f ψ (θ ν) (u (κ ν))) atTop (𝓝 (f x)) := by
  have hθ_gt : Tendsto θ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_lim (Eventually.of_forall hθ_pos)
  have hev_k : ∀ k : ℕ, ∀ᶠ ν in atTop,
      |mollifyKernel f ψ (θ ν) (u k) - f (u k)| < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    simpa only [Function.comp_apply, Real.dist_eq] using
      ((hψ.tendsto_mollifyKernel_of_continuousAt hf_meas hf_bdd (hu_cont k)).comp hθ_gt).eventually
        (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨κ, hκ_top, hκ_ev⟩ := TauCeti.exists_tendsto_atTop_of_forall_eventually hev_k
  refine ⟨κ, hκ_top, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hfu_ev : ∀ᶠ ν in atTop, |f (u (κ ν)) - f x| < ε / 2 := by
    simpa only [Function.comp_apply, Real.dist_eq] using
      (hfu_lim.comp hκ_top).eventually (Metric.ball_mem_nhds (f x) (half_pos hε))
  have hinv_ev : ∀ᶠ ν in atTop, (1 : ℝ) / ((κ ν : ℝ) + 1) < ε / 2 := by
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hκ_top).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hκ_ev.and (hfu_ev.and hinv_ev))
  exact ⟨N, fun ν hν ↦ by
    obtain ⟨h1, h2, h3⟩ := hN ν hν; rw [Real.dist_eq]
    linarith [abs_sub_le (mollifyKernel f ψ (θ ν) (u (κ ν))) (f (u (κ ν))) (f x)]⟩

/-- **Ermoliev--Norkin--Wets epi-convergence theorem**: if `f : E → ℝ` is strongly lower
semicontinuous and globally bounded, `ψ` is a normalized mollifier family, and `θ ν → 0⁺`, then
the mollified functions `mollifyKernel f ψ (θ ν)` `Γ`-converge to `f` in `EReal`. -/
theorem IsMollifierFamily.tendstoGamma_mollifyKernel {f : E → ℝ} {ψ : ℝ → E → ℝ}
    (hψ : IsMollifierFamily ψ) (hf : IsStronglyLowerSemicontinuous f)
    (hf_bdd : ∃ M : ℝ, ∀ z : E, |f z| ≤ M) {θ : ℕ → ℝ} (hθ_pos : ∀ ν : ℕ, 0 < θ ν)
    (hθ_lim : Tendsto θ atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun ν x ↦ (mollifyKernel f ψ (θ ν) x : EReal))
      (fun x ↦ (f x : EReal)) where
  le_liminf _ _ hu := le_liminf_mollifyKernel hψ hf.lowerSemicontinuous hf_bdd hθ_pos hθ_lim hu
  exists_tendsto_limsup_le x := by
    obtain ⟨u, hu_lim, hu_cont, hfu_lim⟩ := (hf x).2
    obtain ⟨κ, hκ_top, hlim⟩ := recovery_mollifyKernel hψ hf.lowerSemicontinuous.measurable hf_bdd
      hθ_pos hθ_lim hu_cont hfu_lim
    exact ⟨fun ν ↦ u (κ ν), hu_lim.comp hκ_top,
      ((continuous_coe_real_ereal.tendsto (f x)).comp hlim).limsup_eq.le⟩

/-- Unconditional compact lower bound for mollified infima: on every compact subset `K ⊆ E`,
`⨅ x : K, f x ≤ liminf_ν ⨅ x : K, mollifyKernel f ψ (θ ν) x`. -/
theorem IsMollifierFamily.iInf_le_liminf_iInf_mollifyKernel_of_isCompact {f : E → ℝ} {ψ : ℝ → E → ℝ}
    (hψ : IsMollifierFamily ψ) (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : ∃ M : ℝ, ∀ z : E, |f z| ≤ M) {θ : ℕ → ℝ} (hθ_pos : ∀ ν : ℕ, 0 < θ ν)
    (hθ_lim : Tendsto θ atTop (𝓝 0)) {K : Set E} (hK : IsCompact K) :
    (⨅ x : K, (f x : EReal)) ≤
      Filter.liminf (fun ν : ℕ ↦ ⨅ x : K, (mollifyKernel f ψ (θ ν) x : EReal)) atTop := by
  by_contra! hlt; obtain ⟨c, hlc, hcf⟩ := exists_between hlt
  obtain ⟨φ, hφ, hφP⟩ :=
    extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hlc)
  choose y hy using fun j ↦ iInf_lt_iff.mp (hφP j)
  obtain ⟨x₀, hx₀K, ψ', hψ', hx₀_lim⟩ := hK.tendsto_subseq fun j ↦ (y j).2
  have hle := le_liminf_mollifyKernel hψ hf_lsc hf_bdd (fun j ↦ hθ_pos _)
    (hθ_lim.comp (hφ.tendsto_atTop.comp hψ'.tendsto_atTop)) hx₀_lim
  have hlim_le : Filter.liminf (fun j ↦
      (mollifyKernel f ψ (θ (φ (ψ' j))) (y (ψ' j)) : EReal)) atTop ≤ c :=
    liminf_le_of_frequently_le
      (Eventually.of_forall fun j ↦ (hy (ψ' j)).le).frequently (by isBoundedDefault)
  exact hcf.not_ge ((iInf_le (fun x : K ↦ (f x : EReal)) ⟨x₀, hx₀K⟩).trans (hle.trans hlim_le))

/-- Subtype `Γ`-convergence of mollified approximations on `K` whenever every point of `K` can be
approximated within `K` by continuity points of `f` in `E`. -/
theorem IsMollifierFamily.tendstoGamma_mollifyKernel_subtype {f : E → ℝ} {ψ : ℝ → E → ℝ}
    (hψ : IsMollifierFamily ψ) (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : ∃ M : ℝ, ∀ z : E, |f z| ≤ M) {θ : ℕ → ℝ} (hθ_pos : ∀ ν : ℕ, 0 < θ ν)
    (hθ_lim : Tendsto θ atTop (𝓝 0)) {K : Set E}
    (hrec : ∀ x ∈ K, ∃ u : ℕ → E, (∀ k : ℕ, u k ∈ K) ∧ Tendsto u atTop (𝓝 x) ∧
      (∀ k : ℕ, ContinuousAt f (u k)) ∧ Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f x))) :
    TauCeti.TendstoGamma (fun ν (x : K) ↦ (mollifyKernel f ψ (θ ν) x : EReal))
      (fun (x : K) ↦ (f x : EReal)) where
  le_liminf x u hu := le_liminf_mollifyKernel hψ hf_lsc hf_bdd hθ_pos hθ_lim
    ((continuous_subtype_val.tendsto x).comp hu)
  exists_tendsto_limsup_le x := by
    obtain ⟨u, huK, hu_lim, hu_cont, hfu_lim⟩ := hrec x.1 x.2
    obtain ⟨κ, hκ_top, hlim⟩ := recovery_mollifyKernel hψ hf_lsc.measurable hf_bdd
      hθ_pos hθ_lim hu_cont hfu_lim
    exact ⟨fun ν ↦ ⟨u (κ ν), huK (κ ν)⟩, tendsto_subtype_rng.mpr (hu_lim.comp hκ_top),
      ((continuous_coe_real_ereal.tendsto (f x.1)).comp hlim).limsup_eq.le⟩

/-- Compact infimum convergence via `TauCeti.TendstoGamma.tendsto_iInf` under `K`-relative
continuity-point recovery. -/
theorem IsMollifierFamily.tendsto_iInf_mollifyKernel_of_isCompact {f : E → ℝ} {ψ : ℝ → E → ℝ}
    (hψ : IsMollifierFamily ψ) (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : ∃ M : ℝ, ∀ z : E, |f z| ≤ M) {θ : ℕ → ℝ} (hθ_pos : ∀ ν : ℕ, 0 < θ ν)
    (hθ_lim : Tendsto θ atTop (𝓝 0)) {K : Set E} (hK : IsCompact K)
    (hrec : ∀ x ∈ K, ∃ u : ℕ → E, (∀ k : ℕ, u k ∈ K) ∧ Tendsto u atTop (𝓝 x) ∧
      (∀ k : ℕ, ContinuousAt f (u k)) ∧ Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f x))) :
    Tendsto (fun ν : ℕ ↦ ⨅ x : K, (mollifyKernel f ψ (θ ν) x : EReal)) atTop
      (𝓝 (⨅ x : K, (f x : EReal))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact (hψ.tendstoGamma_mollifyKernel_subtype hf_lsc hf_bdd hθ_pos hθ_lim hrec).tendsto_iInf
    (TauCeti.equicoercive_def.mpr fun _ ↦ ⟨Set.univ, isCompact_univ, fun _ _ _ ↦ Set.mem_univ _⟩)

/-- Compact infimum convergence when `f` is continuous at every point of `K` (in `E`). -/
theorem IsMollifierFamily.tendsto_iInf_mollifyKernel_of_isCompact_of_continuousAt {f : E → ℝ}
    {ψ : ℝ → E → ℝ} (hψ : IsMollifierFamily ψ) (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : ∃ M : ℝ, ∀ z : E, |f z| ≤ M) {θ : ℕ → ℝ} (hθ_pos : ∀ ν : ℕ, 0 < θ ν)
    (hθ_lim : Tendsto θ atTop (𝓝 0)) {K : Set E} (hK : IsCompact K)
    (hcont : ∀ x ∈ K, ContinuousAt f x) :
    Tendsto (fun ν : ℕ ↦ ⨅ x : K, (mollifyKernel f ψ (θ ν) x : EReal)) atTop
      (𝓝 (⨅ x : K, (f x : EReal))) :=
  hψ.tendsto_iInf_mollifyKernel_of_isCompact hf_lsc hf_bdd hθ_pos hθ_lim hK
    fun x hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, tendsto_const_nhds, fun _ ↦ hcont x hx, tendsto_const_nhds⟩

/-- Compact infimum convergence for strongly lower semicontinuous `f` whenever the infimum of `f`
over `K` coincides with its infimum over `interior K`. -/
theorem IsMollifierFamily.tendsto_iInf_mollifyKernel_of_isCompact_of_iInf_interior {f : E → ℝ}
    {ψ : ℝ → E → ℝ} (hψ : IsMollifierFamily ψ) (hf : IsStronglyLowerSemicontinuous f)
    (hf_bdd : ∃ M : ℝ, ∀ z : E, |f z| ≤ M) {θ : ℕ → ℝ} (hθ_pos : ∀ ν : ℕ, 0 < θ ν)
    (hθ_lim : Tendsto θ atTop (𝓝 0)) {K : Set E} (hK : IsCompact K)
    (hint : (⨅ x : K, (f x : EReal)) = ⨅ x : interior K, (f x : EReal)) :
    Tendsto (fun ν : ℕ ↦ ⨅ x : K, (mollifyKernel f ψ (θ ν) x : EReal)) atTop
      (𝓝 (⨅ x : K, (f x : EReal))) := by
  refine tendsto_of_le_liminf_of_limsup_le (hψ.iInf_le_liminf_iInf_mollifyKernel_of_isCompact
    hf.lowerSemicontinuous hf_bdd hθ_pos hθ_lim hK) ?_
  rw [hint]; refine le_iInf fun x₀ ↦ ?_
  obtain ⟨u, hu_lim, hu_cont, hfu_lim⟩ := (hf x₀.1).2
  have hθ_gt : Tendsto θ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_lim (Eventually.of_forall hθ_pos)
  refine ge_of_tendsto ((continuous_coe_real_ereal.tendsto (f x₀.1)).comp hfu_lim) ?_
  filter_upwards [hu_lim.eventually (isOpen_interior.mem_nhds x₀.2)] with k hk
  have hlim_k : Tendsto (fun ν : ℕ ↦ (mollifyKernel f ψ (θ ν) (u k) : EReal)) atTop
      (𝓝 (f (u k) : EReal)) := (continuous_coe_real_ereal.tendsto (f (u k))).comp
    ((hψ.tendsto_mollifyKernel_of_continuousAt hf.lowerSemicontinuous.measurable hf_bdd
      (hu_cont k)).comp hθ_gt)
  exact (Filter.limsup_le_limsup (Eventually.of_forall fun ν ↦ iInf_le
    (fun x : K ↦ (mollifyKernel f ψ (θ ν) x : EReal)) ⟨u k, interior_subset hk⟩)).trans
    hlim_k.limsup_eq.le

/-- Global infimum convergence via `TauCeti.TendstoGamma.tendsto_iInf` when `E` is compact. -/
theorem IsMollifierFamily.tendsto_iInf_mollifyKernel_of_compactSpace [CompactSpace E]
    {f : E → ℝ} {ψ : ℝ → E → ℝ} (hψ : IsMollifierFamily ψ)
    (hf : IsStronglyLowerSemicontinuous f) (hf_bdd : ∃ M : ℝ, ∀ z : E, |f z| ≤ M)
    {θ : ℕ → ℝ} (hθ_pos : ∀ ν : ℕ, 0 < θ ν) (hθ_lim : Tendsto θ atTop (𝓝 0)) :
    Tendsto (fun ν : ℕ ↦ ⨅ x : E, (mollifyKernel f ψ (θ ν) x : EReal)) atTop
      (𝓝 (⨅ x : E, (f x : EReal))) :=
  (hψ.tendstoGamma_mollifyKernel hf hf_bdd hθ_pos hθ_lim).tendsto_iInf
    (TauCeti.equicoercive_def.mpr fun _ ↦ ⟨Set.univ, isCompact_univ, fun _ _ _ ↦ Set.mem_univ _⟩)

end MollifierConvergence

/-! ### 4. Witnesses, sharpness, and erratum counterexamples on `ℝ` -/

section Witnesses

private lemma continuousAt_indicator_Ioi_of_pos {x : ℝ} (hx : 0 < x) :
    ContinuousAt (Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ)) x :=
  (continuousAt_const (y := (1 : ℝ))).congr (by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    simp only [Set.indicator_of_mem hy, Pi.one_apply])

private lemma continuousAt_indicator_Ioi_of_neg {x : ℝ} (hx : x < 0) :
    ContinuousAt (Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ)) x :=
  (continuousAt_const (y := (0 : ℝ))).congr (by
    filter_upwards [isOpen_Iio.mem_nhds hx] with y (hy : y < 0)
    simp only [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (not_lt.mpr hy.le))])

private lemma indicator_Ioi_abs_le_one (z : ℝ) :
    |Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ) z| ≤ 1 := by
  by_cases hz : z ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem hz, Pi.one_apply, abs_one, le_refl]
  · simp only [Set.indicator_of_notMem hz, abs_zero, zero_le_one]

/-- The strict right half-line indicator `Set.indicator (Set.Ioi (0 : ℝ)) 1` is strongly lower
semicontinuous on `ℝ` despite being discontinuous at `0`. -/
theorem isStronglyLowerSemicontinuous_indicator_Ioi :
    IsStronglyLowerSemicontinuous (Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ)) := by
  set f : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) 1
  have hlsc : LowerSemicontinuous f := isOpen_Ioi.lowerSemicontinuous_indicator zero_le_one
  intro x; rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact IsStronglyLowerSemicontinuousAt.of_continuousAt (continuousAt_indicator_Ioi_of_neg hx)
  · refine ⟨hlsc 0, ⟨fun k : ℕ ↦ -((1 : ℝ) / ((k : ℝ) + 1)), ?_,
      fun _ ↦ continuousAt_indicator_Ioi_of_neg (neg_lt_zero.mpr (by positivity)), ?_⟩⟩
    · simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    · have hconst : (fun k : ℕ ↦ f (-((1 : ℝ) / ((k : ℝ) + 1)))) = fun _ ↦ f 0 := by
        ext k; have hk : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
        simp only [f, Set.indicator_of_notMem
            (Set.mem_Ioi.not.mpr (not_lt.mpr (neg_nonpos.mpr hk))),
          Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (lt_irrefl (0 : ℝ)))]
      rw [hconst]; exact tendsto_const_nhds
  · exact IsStronglyLowerSemicontinuousAt.of_continuousAt (continuousAt_indicator_Ioi_of_pos hx)

/-- `Set.indicator (Set.Ioi (0 : ℝ)) 1` is discontinuous at `0`. -/
theorem not_continuousAt_indicator_Ioi_zero :
    ¬ ContinuousAt (Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ)) 0 := by
  intro hcont; obtain ⟨δ, hδ, hball⟩ := (Metric.continuousAt_iff.mp hcont) (1 / 2) (by norm_num)
  have hval := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  rw [Set.indicator_of_mem (half_pos hδ), Pi.one_apply, Set.indicator_of_notMem
    (Set.mem_Ioi.not.mpr (lt_irrefl (0 : ℝ))), Real.dist_eq, sub_zero, abs_one] at hval
  linarith

/-- The negative singleton indicator `-Set.indicator {(0 : ℝ)} 1` is classically lower
semicontinuous everywhere on `ℝ`. -/
theorem lowerSemicontinuous_neg_indicator_singleton :
    LowerSemicontinuous (-Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ)) := by
  have hEq : (-Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ)) =
      Set.indicator ({0} : Set ℝ) (fun _ ↦ (-1 : ℝ)) := by ext x; by_cases hx : x = 0 <;> simp [hx]
  rw [hEq]; exact isClosed_singleton.lowerSemicontinuous_indicator (by norm_num)

/-- `-Set.indicator {(0 : ℝ)} 1` fails to be strongly lower semicontinuous at `0`. -/
theorem not_isStronglyLowerSemicontinuousAt_neg_indicator_singleton_zero :
    ¬ IsStronglyLowerSemicontinuousAt (-Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ)) 0 := by
  set f : ℝ → ℝ := -Set.indicator ({0} : Set ℝ) 1
  have hf0 : f 0 = -1 := by simp [f]
  intro ⟨_, u, _, hu_cont, hfu_lim⟩
  have hnot0 : ∀ k : ℕ, u k ≠ 0 := fun k hk ↦ by
    obtain ⟨δ, hδ, hball⟩ := (Metric.continuousAt_iff.mp (hk ▸ hu_cont k)) (1 / 2) (by norm_num)
    have hval := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    have hfz : f (δ / 2) = 0 := by simp only [f, Pi.neg_apply,
      Set.indicator_of_notMem (mem_singleton_iff.not.mpr (half_pos hδ).ne'), neg_zero]
    rw [hfz, hf0, Real.dist_eq] at hval; norm_num at hval
  have hfu_zero : (fun k : ℕ ↦ f (u k)) = fun _ ↦ 0 := by ext k; simp only [f, Pi.neg_apply,
    Set.indicator_of_notMem (mem_singleton_iff.not.mpr (hnot0 k)), neg_zero]
  rw [hfu_zero, hf0] at hfu_lim
  have h10 : (-1 : ℝ) = 0 := tendsto_nhds_unique hfu_lim tendsto_const_nhds; norm_num at h10

/-- Every mollification of `-Set.indicator {(0 : ℝ)} 1` vanishes identically on `ℝ`. -/
theorem mollifyKernel_neg_indicator_singleton_eq_zero (ψ : ℝ → ℝ → ℝ) (θ x : ℝ) :
    mollifyKernel (-Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ)) ψ θ x = 0 := by
  rw [mollifyKernel_apply]
  refine (integral_congr_ae (g := fun _ : ℝ ↦ (0 : ℝ)) ?_).trans (integral_zero ℝ ℝ)
  have hne : ∀ᵐ z : ℝ ∂volume, z ≠ -x := by
    rw [ae_iff]; simp only [ne_eq, Decidable.not_not, Set.ofPred_eq_eq_singleton,
      Real.volume_singleton]
  filter_upwards [hne] with z hz
  simp only [Pi.neg_apply, Set.indicator_of_notMem
    (mem_singleton_iff.not.mpr (fun heq ↦ hz (by linarith) : x + z ≠ 0)), neg_zero, zero_mul]

/-- The mollifications of `-Set.indicator {(0 : ℝ)} 1` `Γ`-converge to `0` everywhere on `ℝ`. -/
theorem tendstoGamma_mollifyKernel_neg_indicator_singleton_zero (ψ : ℝ → ℝ → ℝ) (θ : ℕ → ℝ) :
    TauCeti.TendstoGamma
      (fun ν x ↦ (mollifyKernel (-Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ)) ψ (θ ν) x : EReal))
      (fun _ : ℝ ↦ (0 : EReal)) where
  le_liminf _ _ _ := by
    simp only [mollifyKernel_neg_indicator_singleton_eq_zero, EReal.coe_zero, liminf_const, le_rfl]
  exists_tendsto_limsup_le x := ⟨fun _ ↦ x, tendsto_const_nhds, by
    simp only [mollifyKernel_neg_indicator_singleton_eq_zero, EReal.coe_zero, limsup_const, le_rfl]⟩

/-- The mollifications of `-Set.indicator {(0 : ℝ)} 1` fail to `Γ`-converge to
`-Set.indicator {(0 : ℝ)} 1`. -/
theorem not_tendstoGamma_mollifyKernel_neg_indicator_singleton (ψ : ℝ → ℝ → ℝ) (θ : ℕ → ℝ) :
    ¬ TauCeti.TendstoGamma
        (fun ν x ↦ (mollifyKernel (-Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ)) ψ (θ ν) x : EReal))
        (fun x ↦ ((-Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ)) x : EReal)) := by
  intro h; obtain ⟨u, _, hlim⟩ := h.exists_tendsto_limsup_le 0
  simp only [mollifyKernel_neg_indicator_singleton_eq_zero, EReal.coe_zero, limsup_const,
    Pi.neg_apply, Set.indicator_of_mem (mem_singleton (0 : ℝ)), Pi.one_apply, EReal.coe_neg,
    EReal.coe_one] at hlim
  have hle : (0 : ℝ) ≤ (-1 : ℝ) := EReal.coe_le_coe_iff.mp hlim; norm_num at hle

/-- Counterexample showing that pointwise continuity of `g` at `0` alone does not preserve
strong lower semicontinuity under addition. -/
theorem exists_not_isStronglyLowerSemicontinuousAt_add_of_continuousAt :
    ∃ f g : ℝ → ℝ, IsStronglyLowerSemicontinuous f ∧ ContinuousAt g 0 ∧
      ¬ IsStronglyLowerSemicontinuousAt (fun x ↦ f x + g x) 0 := by
  classical
  let f : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) 1
  let g : ℝ → ℝ := fun y ↦ if ∃ q : ℚ, (q : ℝ) = y then y else 0
  refine ⟨f, g, isStronglyLowerSemicontinuous_indicator_Ioi, ?_, ?_⟩
  · rw [Metric.continuousAt_iff]; intro ε hε; refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
    have hg0 : g 0 = 0 := ite_eq_left ⟨0, Rat.cast_zero⟩
    rw [hg0, Real.dist_eq, sub_zero]; rw [Real.dist_eq, sub_zero] at hy
    by_cases hq : ∃ q : ℚ, (q : ℝ) = y
    · simpa only [g, ite_eq_left hq] using hy
    · simpa only [g, ite_eq_right hq, abs_zero] using hε
  · have hg_not_cont : ∀ y : ℝ, y ≠ 0 → ¬ ContinuousAt g y := fun y hy hcont ↦ by
      obtain ⟨δ, hδ, hball⟩ := (Metric.continuousAt_iff.mp hcont) (|y| / 2) (by positivity)
      set r : ℝ := min δ (|y| / 2); have hr : 0 < r := lt_min hδ (by positivity)
      by_cases hq : ∃ q : ℚ, (q : ℝ) = y
      · obtain ⟨w, hw_irr, hw_lt⟩ := exists_irrational_btwn (sub_lt_self y hr)
        have hval := hball (x := w) (by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [min_le_left δ (|y| / 2)], by linarith [hw_lt.2]⟩)
        dsimp only [g] at hval; rw [ite_eq_right (fun ⟨q, hqw⟩ ↦ hw_irr.ne_rat q hqw.symm),
          ite_eq_left hq, Real.dist_eq, zero_sub, abs_neg] at hval; linarith [abs_pos.mpr hy]
      · obtain ⟨q, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right y hr)
        have hval := hball (x := (q : ℝ)) (by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hq_lt.1], by linarith [hq_lt.2, min_le_left δ (|y| / 2)]⟩)
        dsimp only [g] at hval; rw [ite_eq_left ⟨q, rfl⟩, ite_eq_right hq, Real.dist_eq,
          sub_zero] at hval
        have hq_sub : |(q : ℝ) - y| < r := by rw [abs_lt]; exact ⟨by linarith, by linarith⟩
        linarith [abs_sub_abs_le_abs_sub y (q : ℝ), abs_sub_comm y (q : ℝ),
          min_le_right δ (|y| / 2)]
    have hnot_cont : ∀ y : ℝ, ¬ ContinuousAt (fun z ↦ f z + g z) y := fun y hcont ↦ by
      rcases lt_trichotomy y 0 with hy | rfl | hy
      · refine hg_not_cont y hy.ne (hcont.congr ?_)
        filter_upwards [isOpen_Iio.mem_nhds hy] with z (hz : z < 0)
        simp only [f, Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (not_lt.mpr hz.le)), zero_add]
      · obtain ⟨δ, hδ, hball⟩ := (Metric.continuousAt_iff.mp hcont) (1 / 2) (by norm_num)
        set z : ℝ := min (δ / 2) (1 / 4); have hz_pos : 0 < z := lt_min (half_pos hδ) (by norm_num)
        have hval := hball (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos]; linarith [min_le_left (δ / 2) (1 / 4)])
        have hf0 : f 0 = 0 := Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (lt_irrefl (0 : ℝ))) _
        have hg0 : g 0 = 0 := ite_eq_left ⟨0, Rat.cast_zero⟩
        have hfz : f z = 1 := Set.indicator_of_mem (Set.mem_Ioi.mpr hz_pos) _
        have hgz : 0 ≤ g z := by by_cases hq : ∃ q : ℚ, (q : ℝ) = z <;> simp [g, hq, hz_pos.le]
        rw [hf0, hg0, add_zero, hfz, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hval
        linarith
      · refine hg_not_cont y hy.ne' ((hcont.sub (continuousAt_const (y := (1 : ℝ)))).congr ?_)
        filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
        simp only [Pi.sub_apply, f, Set.indicator_of_mem hz, Pi.one_apply, add_sub_cancel_left]
    intro ⟨_, u, _, hu_cont, _⟩; exact hnot_cont (u 0) (hu_cont 0)

/-- Counterexample showing that unrestricted compact infimum convergence fails for
`f = Set.indicator (Set.Ioi 0) 1`, `K = {0}`, and the rescaled indicator mollifier of `(0, 1)`. -/
theorem exists_isCompact_not_tendsto_iInf_mollifyKernel :
    ∃ (f : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (θ : ℕ → ℝ) (K : Set ℝ),
      IsStronglyLowerSemicontinuous f ∧ (∃ M : ℝ, ∀ z, |f z| ≤ M) ∧
      IsMollifierFamily ψ ∧ (∀ ν, 0 < θ ν) ∧ Tendsto θ atTop (𝓝 0) ∧
      IsCompact K ∧ K.Nonempty ∧
      ¬ Tendsto (fun ν : ℕ ↦ ⨅ x : K, (mollifyKernel f ψ (θ ν) x : EReal)) atTop
        (𝓝 (⨅ x : K, (f x : EReal))) := by
  let f : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) 1
  let φ : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) 1) 1
  let ψ : ℝ → ℝ → ℝ := fun θ z ↦ (θ ^ Module.finrank ℝ ℝ)⁻¹ * φ (θ⁻¹ • z)
  let θ : ℕ → ℝ := fun ν ↦ 1 / ((ν : ℝ) + 1)
  have hφ_int : Integrable φ := (integrableOn_const (hs := measure_Ioo_lt_top.ne)
    (C := (1 : ℝ))).integrable_indicator measurableSet_Ioo
  have hφ_one : ∫ z : ℝ, φ z = 1 := by simp [φ, integral_indicator measurableSet_Ioo]
  have hψ : IsMollifierFamily ψ := isMollifierFamily_rescaled
    (fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z) hφ_int hφ_one
  have hθ_pos : ∀ ν : ℕ, 0 < θ ν := fun ν ↦ by dsimp [θ]; positivity
  refine ⟨f, ψ, θ, {0}, isStronglyLowerSemicontinuous_indicator_Ioi, ⟨1, indicator_Ioi_abs_le_one⟩,
    hψ, hθ_pos, tendsto_one_div_add_atTop_nhds_zero_nat, isCompact_singleton, singleton_nonempty 0,
    ?_⟩
  have hmoll0 : ∀ ν : ℕ, mollifyKernel f ψ (θ ν) 0 = 1 := fun ν ↦ by
    rw [mollifyKernel_apply, ← hψ.integral_eq_one (hθ_pos ν)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only; rw [zero_add]
    by_cases hz : z ∈ Set.Ioi (0 : ℝ)
    · simp only [f, Set.indicator_of_mem hz, Pi.one_apply, one_mul]
    · have hz_not : (θ ν)⁻¹ • z ∉ Set.Ioo (0 : ℝ) 1 := by
        rw [Set.mem_Ioo, not_and_or]; left; rw [smul_eq_mul, not_lt]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hθ_pos ν)).le (not_lt.mp hz)
      simp only [ψ, φ, Set.indicator_of_notMem hz_not, mul_zero]
  have hiInf_moll : ∀ ν : ℕ, (⨅ x : ({0} : Set ℝ), (mollifyKernel f ψ (θ ν) x : EReal)) = 1 :=
    fun ν ↦ le_antisymm
      ((iInf_le _ ⟨0, mem_singleton 0⟩).trans_eq (by rw [hmoll0 ν, EReal.coe_one]))
      (le_iInf fun x ↦ by rw [Set.mem_singleton_iff.mp x.2, hmoll0 ν, EReal.coe_one])
  have hiInf_f : (⨅ x : ({0} : Set ℝ), (f x : EReal)) = 0 := by
    have hf0 : f 0 = 0 := by simp [f]
    exact le_antisymm ((iInf_le _ ⟨0, mem_singleton 0⟩).trans_eq (by rw [hf0, EReal.coe_zero]))
      (le_iInf fun x ↦ by rw [Set.mem_singleton_iff.mp x.2, hf0, EReal.coe_zero])
  intro hlim; simp_rw [hiInf_moll, hiInf_f] at hlim
  have h01 : (0 : ℝ) = 1 := by
    exact_mod_cast tendsto_nhds_unique hlim (tendsto_const_nhds (x := (1 : EReal)))
  norm_num at h01

/-- Non-trivial 1-dimensional witness for `tendsto_iInf_mollifyKernel_of_isCompact`: on
`K = Set.Icc (-1 : ℝ) 1`, the mollified infima of `Set.indicator (Set.Ioi 0) 1` converge to
`0 = ⨅ x : K, f x`. -/
theorem tendsto_iInf_mollifyKernel_indicator_Ioi_Icc {ψ : ℝ → ℝ → ℝ} (hψ : IsMollifierFamily ψ)
    {θ : ℕ → ℝ} (hθ_pos : ∀ ν : ℕ, 0 < θ ν) (hθ_lim : Tendsto θ atTop (𝓝 0)) :
    Tendsto (fun ν : ℕ ↦ ⨅ x : Set.Icc (-1 : ℝ) 1,
      (mollifyKernel (Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ)) ψ (θ ν) x : EReal))
      atTop (𝓝 0) := by
  let f : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) 1
  have hf0 : f 0 = 0 := by simp [f]
  have hf_min : (⨅ x : Set.Icc (-1 : ℝ) 1, (f x : EReal)) = 0 :=
    le_antisymm ((iInf_le _ ⟨0, by norm_num⟩).trans_eq (by dsimp; rw [hf0, EReal.coe_zero]))
      (le_iInf fun _ ↦ EReal.coe_nonneg.mpr (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  rw [← hf_min]; refine hψ.tendsto_iInf_mollifyKernel_of_isCompact
    isStronglyLowerSemicontinuous_indicator_Ioi.lowerSemicontinuous ⟨1, indicator_Ioi_abs_le_one⟩
    hθ_pos hθ_lim isCompact_Icc fun x hx ↦ ?_
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · exact ⟨fun _ ↦ x, fun _ ↦ hx, tendsto_const_nhds,
      fun _ ↦ continuousAt_indicator_Ioi_of_neg hx0, tendsto_const_nhds⟩
  · refine ⟨fun k : ℕ ↦ -((1 : ℝ) / ((k : ℝ) + 2)), fun k ↦ ?_, ?_,
      fun _ ↦ continuousAt_indicator_Ioi_of_neg (neg_lt_zero.mpr (by positivity)), ?_⟩
    · exact ⟨by rw [neg_le, neg_neg, div_le_one (by positivity)]; linarith,
        by linarith [(by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2))]⟩
    · have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1) using 2
        dsimp only [Function.comp_apply]; push_cast; ring
      simpa only [neg_zero] using h1.neg
    · have hconst : (fun k : ℕ ↦ f (-((1 : ℝ) / ((k : ℝ) + 2)))) = fun _ ↦ f 0 := by
        ext k; simp only [f, hf0, Set.indicator_apply_eq_zero, Set.mem_Ioi]
        intro hk; linarith [(by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2))]
      rw [hconst]; exact tendsto_const_nhds
  · exact ⟨fun _ ↦ x, fun _ ↦ hx, tendsto_const_nhds,
      fun _ ↦ continuousAt_indicator_Ioi_of_pos hx0, tendsto_const_nhds⟩

end Witnesses

end Topology
