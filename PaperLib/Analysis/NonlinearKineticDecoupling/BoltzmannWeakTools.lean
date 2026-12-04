module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
public import TauCeti.MeasureTheory.Function.L1Space.Dual
public import TauCeti.MeasureTheory.Function.L1Space.WeakCompact

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak $L^1$ Compactness, Diagonal Extraction, and Equi-Integrability Tools

Functional-analytic and measure-theoretic tools for weak $L^1$ compactness and passage-to-the-limit
arguments in kinetic equations: abstract Cantor diagonal subsequence extraction, weak $L^1(\mu)$
convergence (`TendstoWeakL1`) and its preservation properties (nonnegativity, pointwise order,
unbounded-weight Fatou bounds, and quadratically controlled vector-valued moments), uniform
equi-integrability (`UnifEquiIntegrable`), the de la Vallée Poussin $L \log L$ criterion,
Dunford–Pettis sequential weak $L^1$ compactness on finite and $\sigma$-finite exhaustion measure
spaces, and (under standard Lean axioms) nontrivial positive and negative non-vacuity witnesses on
$(\mathbb{R},
\mathrm{volume})$.

## Main declarations

* `MeasureTheory.tendsto_comp_of_eventually_eq_comp`, `MeasureTheory.exists_strictMono_diagonal`.
* `MeasureTheory.TendstoWeakL1`, `MeasureTheory.UnifEquiIntegrable`.
* `MeasureTheory.TendstoWeakL1.integrable_seq`, `MeasureTheory.TendstoWeakL1.integrable_limit`,
  `MeasureTheory.TendstoWeakL1.tendsto_integral_mul`,
  `MeasureTheory.TendstoWeakL1.comp_strictMono`, `MeasureTheory.TendstoWeakL1.congr_limit`,
  `MeasureTheory.TendstoWeakL1.tendsto_setIntegral`, `MeasureTheory.TendstoWeakL1.tendsto_integral`,
  `MeasureTheory.TendstoWeakL1.restrict`.
* `MeasureTheory.tendstoWeakL1_of_strong_L1`, `MeasureTheory.TendstoWeakL1.ae_nonneg`,
  `MeasureTheory.TendstoWeakL1.ae_le`, `MeasureTheory.TendstoWeakL1.integrable_mul_and_integral_le`,
  `MeasureTheory.TendstoWeakL1.tendsto_integral_smul_of_sq_bound`.
* `MeasureTheory.unifEquiIntegrable_of_llogl_bound`,
  `MeasureTheory.exists_subseq_tendstoWeakL1_of_finite`,
  `MeasureTheory.exists_subseq_tendstoWeakL1_of_exhaustion`.
* `MeasureTheory.exists_tendstoWeakL1`, `MeasureTheory.exists_not_tendstoWeakL1`,
  `MeasureTheory.exists_unifEquiIntegrable`, `MeasureTheory.exists_not_unifEquiIntegrable`.

## Source correspondence

* `\label{sec:nkd-boltzmann-renormalized}`: `MeasureTheory.exists_strictMono_diagonal`,
  `MeasureTheory.TendstoWeakL1`, `MeasureTheory.UnifEquiIntegrable`,
  `MeasureTheory.exists_subseq_tendstoWeakL1_of_exhaustion`
* `\label{prop:nkd-boltzmann-weak-l1-compactness}`:
  `MeasureTheory.tendsto_comp_of_eventually_eq_comp`, `MeasureTheory.exists_strictMono_diagonal`,
  `MeasureTheory.TendstoWeakL1`, `MeasureTheory.UnifEquiIntegrable`,
  `MeasureTheory.TendstoWeakL1.integrable_seq`, `MeasureTheory.TendstoWeakL1.integrable_limit`,
  `MeasureTheory.TendstoWeakL1.tendsto_integral_mul`,
  `MeasureTheory.TendstoWeakL1.comp_strictMono`, `MeasureTheory.TendstoWeakL1.congr_limit`,
  `MeasureTheory.TendstoWeakL1.tendsto_setIntegral`, `MeasureTheory.TendstoWeakL1.tendsto_integral`,
  `MeasureTheory.TendstoWeakL1.restrict`, `MeasureTheory.tendstoWeakL1_of_strong_L1`,
  `MeasureTheory.TendstoWeakL1.ae_nonneg`, `MeasureTheory.TendstoWeakL1.ae_le`,
  `MeasureTheory.TendstoWeakL1.integrable_mul_and_integral_le`,
  `MeasureTheory.TendstoWeakL1.tendsto_integral_smul_of_sq_bound`,
  `MeasureTheory.unifEquiIntegrable_of_llogl_bound`,
  `MeasureTheory.exists_subseq_tendstoWeakL1_of_finite`,
  `MeasureTheory.exists_subseq_tendstoWeakL1_of_exhaustion`,
  `MeasureTheory.exists_tendstoWeakL1`, `MeasureTheory.exists_not_tendstoWeakL1`,
  `MeasureTheory.exists_unifEquiIntegrable`, `MeasureTheory.exists_not_unifEquiIntegrable`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Diagonal Subsequence Extraction -/

section DiagonalSubsequence

/-- If `φ₂` eventually equals `φ₁ ∘ θ` with `θ → ∞`, then any limit along `φ₁` is preserved
along `φ₂`. -/
lemma tendsto_comp_of_eventually_eq_comp {α : Type*} {l : Filter α} {u : ℕ → α}
    {φ₁ φ₂ : ℕ → ℕ} (h : Tendsto (u ∘ φ₁) atTop l)
    (htail : ∃ (N : ℕ) (θ : ℕ → ℕ),
      Tendsto θ atTop atTop ∧ ∀ n, N ≤ n → φ₂ n = φ₁ (θ n)) :
    Tendsto (u ∘ φ₂) atTop l := by
  obtain ⟨N, θ, hθ, hEq⟩ := htail
  refine (h.comp hθ).congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simp [Function.comp_apply, hEq n hn]

/-- Abstract Cantor diagonal extraction: given a countable family of subsequence predicates `P k`
such that each `P k` can be achieved by passing to a further subsequence and is stable under taking
eventual tails through unbounded maps, there exists a single strictly increasing sequence `Φ`
satisfying `P k Φ` for all `k`. -/
theorem exists_strictMono_diagonal {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ k (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (φ ∘ ψ))
    (htail : ∀ k (φ₁ φ₂ : ℕ → ℕ), P k φ₁ →
      (∃ (N : ℕ) (θ : ℕ → ℕ),
        Tendsto θ atTop atTop ∧ ∀ n, N ≤ n → φ₂ n = φ₁ (θ n)) →
      P k φ₂) :
    ∃ Φ : ℕ → ℕ, StrictMono Φ ∧ ∀ k, P k Φ := by
  classical
  let step : ∀ k, {φ : ℕ → ℕ // StrictMono φ} → {ψ : ℕ → ℕ // StrictMono ψ} :=
    fun k φ ↦
      let h := hstep k φ.1 φ.2
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hstep_P : ∀ k (φ : {φ : ℕ → ℕ // StrictMono φ}),
      P k (φ.1 ∘ (step k φ).1) := fun k φ ↦
    (Classical.choose_spec (hstep k φ.1 φ.2)).2
  let σ : ℕ → {φ : ℕ → ℕ // StrictMono φ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
      ⟨prev.1 ∘ (step k prev).1, prev.2.comp (step k prev).2⟩
  have hσ_succ : ∀ k, (σ (k + 1)).1 = (σ k).1 ∘ (step k (σ k)).1 := fun _ ↦ rfl
  have hσ_P : ∀ k, P k (σ (k + 1)).1 := fun k ↦ hstep_P k (σ k)
  have hfactor : ∀ k m, k ≤ m →
      ∃ r : ℕ → ℕ, StrictMono r ∧ (σ m).1 = (σ k).1 ∘ r := by
    intro k m hkm
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
      subst hk0
      exact ⟨id, strictMono_id, rfl⟩
    | succ m ih =>
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · exact ⟨id, strictMono_id, rfl⟩
      · obtain ⟨r, hr, hEq⟩ := ih (Nat.lt_succ_iff.mp hlt)
        refine ⟨r ∘ (step m (σ m)).1, hr.comp (step m (σ m)).2, ?_⟩
        rw [hσ_succ, hEq]
        rfl
  let Φ : ℕ → ℕ := fun n ↦ (σ (n + 1)).1 n
  have hΦ_mono : StrictMono Φ := by
    intro a b hab
    obtain ⟨r, hr, hEq⟩ := hfactor (a + 1) (b + 1) (Nat.add_le_add_right hab.le 1)
    change (σ (a + 1)).1 a < (σ (b + 1)).1 b
    rw [hEq, Function.comp_apply]
    exact (σ (a + 1)).2 (lt_of_lt_of_le hab (hr.id_le b))
  refine ⟨Φ, hΦ_mono, fun k ↦ htail k (σ (k + 1)).1 Φ (hσ_P k) ?_⟩
  let θ : ℕ → ℕ := fun n ↦
    if h : k ≤ n then
      (Classical.choose (hfactor (k + 1) (n + 1) (Nat.add_le_add_right h 1))) n
    else n
  have hθ_eq : ∀ n, k ≤ n → Φ n = (σ (k + 1)).1 (θ n) := by
    intro n hn
    change (σ (n + 1)).1 n = (σ (k + 1)).1 (θ n)
    simp only [θ, hn, ↓reduceDIte]
    have hEq := (Classical.choose_spec (hfactor (k + 1) (n + 1) (Nat.add_le_add_right hn 1))).2
    exact congrFun hEq n
  have hθ_ge : ∀ n, k ≤ n → n ≤ θ n := by
    intro n hn
    simp only [θ, hn, ↓reduceDIte]
    exact (Classical.choose_spec (hfactor (k + 1) (n + 1) (Nat.add_le_add_right hn 1))).1.id_le n
  have hθ_tendsto : Tendsto θ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨max k M, fun n hn ↦ ?_⟩
    exact (le_max_right k M).trans ((hn).trans (hθ_ge n ((le_max_left k M).trans hn)))
  exact ⟨k, θ, hθ_tendsto, hθ_eq⟩

end DiagonalSubsequence

/-! ### Weak $L^1$ Convergence and Dunford–Pettis Compactness -/

section WeakL1

variable {α : Type*} [MeasurableSpace α]

/-- Weak $L^1(\mu)$ convergence of a sequence of real-valued functions `u n` to `f`: all `u n` and
`f` are integrable, and `∫ u n * g ∂μ → ∫ f * g ∂μ` for every essentially bounded test function
`g`. -/
def TendstoWeakL1 (μ : Measure α) (u : ℕ → α → ℝ) (f : α → ℝ) : Prop :=
  (∀ n, Integrable (u n) μ) ∧ Integrable f μ ∧
    ∀ g : α → ℝ, AEStronglyMeasurable g μ → (∃ M : ℝ, ∀ᵐ x ∂μ, |g x| ≤ M) →
      Tendsto (fun n ↦ ∫ x, u n x * g x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ))

/-- Uniform equi-integrability of a sequence of functions in $L^1(\mu)$. -/
def UnifEquiIntegrable (μ : Measure α) (u : ℕ → α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ n (s : Set α), MeasurableSet s → μ s ≤ ENNReal.ofReal δ →
      ∫ x in s, |u n x| ∂μ ≤ ε

/-- Every term `u n` of a weakly $L^1(\mu)$-convergent sequence is integrable. -/
lemma TendstoWeakL1.integrable_seq {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ}
    (h : TendstoWeakL1 μ u f) (n : ℕ) : Integrable (u n) μ := h.1 n

/-- The weak $L^1(\mu)$ limit `f` is integrable. -/
lemma TendstoWeakL1.integrable_limit {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ}
    (h : TendstoWeakL1 μ u f) : Integrable f μ := h.2.1

/-- Weak $L^1(\mu)$ convergence yields convergence of `∫ x, u n x * g x ∂μ` to
`∫ x, f x * g x ∂μ` for every a.e. strongly measurable, essentially bounded test function `g`. -/
lemma TendstoWeakL1.tendsto_integral_mul {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ}
    (h : TendstoWeakL1 μ u f) {g : α → ℝ} (hg_meas : AEStronglyMeasurable g μ)
    (hg_bdd : ∃ M : ℝ, ∀ᵐ x ∂μ, |g x| ≤ M) :
    Tendsto (fun n ↦ ∫ x, u n x * g x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) :=
  h.2.2 g hg_meas hg_bdd

/-- Weak $L^1(\mu)$ convergence is preserved under passing to any strictly monotone subsequence. -/
lemma TendstoWeakL1.comp_strictMono {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ}
    (h : TendstoWeakL1 μ u f) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoWeakL1 μ (u ∘ φ) f :=
  ⟨fun n ↦ h.1 (φ n), h.2.1, fun g hgm hgb ↦ (h.2.2 g hgm hgb).comp hφ.tendsto_atTop⟩

/-- Weak $L^1(\mu)$ convergence is preserved when replacing the limit by an a.e. equal function. -/
lemma TendstoWeakL1.congr_limit {μ : Measure α} {u : ℕ → α → ℝ} {f₁ f₂ : α → ℝ}
    (h : TendstoWeakL1 μ u f₁) (hEq : f₁ =ᵐ[μ] f₂) :
    TendstoWeakL1 μ u f₂ := by
  refine ⟨h.1, h.2.1.congr hEq, fun g hgm hgb ↦ ?_⟩
  have heq : (∫ x, f₁ x * g x ∂μ) = ∫ x, f₂ x * g x ∂μ :=
    integral_congr_ae (hEq.mono fun x hx ↦ by dsimp only; rw [hx])
  simpa only [heq] using h.2.2 g hgm hgb

/-- Weak $L^1(\mu)$ convergence implies convergence of set integrals over any measurable set
`s`. -/
lemma TendstoWeakL1.tendsto_setIntegral {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ}
    (h : TendstoWeakL1 μ u f) {s : Set α} (hs : MeasurableSet s) :
    Tendsto (fun n ↦ ∫ x in s, u n x ∂μ) atTop (𝓝 (∫ x in s, f x ∂μ)) := by
  have hg_meas : AEStronglyMeasurable (s.indicator (fun _ : α ↦ (1 : ℝ))) μ :=
    aestronglyMeasurable_const.indicator hs
  have hg_bdd : ∃ M : ℝ, ∀ᵐ x ∂μ, |s.indicator (fun _ : α ↦ (1 : ℝ)) x| ≤ M :=
    ⟨1, Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ s <;> simp [hx]⟩
  have hlim := h.2.2 _ hg_meas hg_bdd
  have hEq : ∀ v : α → ℝ,
      (∫ x, v x * s.indicator (fun _ ↦ (1 : ℝ)) x ∂μ) = ∫ x in s, v x ∂μ := by
    intro v
    rw [← integral_indicator hs]
    congr 1; ext x; by_cases hx : x ∈ s <;> simp [hx]
  simpa only [hEq] using hlim

/-- Weak $L^1(\mu)$ convergence implies convergence of total integrals. -/
lemma TendstoWeakL1.tendsto_integral {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ}
    (h : TendstoWeakL1 μ u f) :
    Tendsto (fun n ↦ ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  simpa using h.2.2 (fun _ ↦ 1) aestronglyMeasurable_const
    ⟨1, Eventually.of_forall fun _ ↦ by simp⟩

/-- Weak $L^1(\mu)$ convergence restricts to `μ.restrict s` for any measurable set `s`. -/
lemma TendstoWeakL1.restrict {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ}
    (h : TendstoWeakL1 μ u f) {s : Set α} (hs : MeasurableSet s) :
    TendstoWeakL1 (μ.restrict s) u f := by
  refine ⟨fun n ↦ (h.1 n).integrableOn, h.2.1.integrableOn, fun g hgm hgb ↦ ?_⟩
  obtain ⟨M, hM⟩ := hgb
  let g₀ : α → ℝ := s.indicator (hgm.mk g)
  have hg₀_meas : AEStronglyMeasurable g₀ μ :=
    hgm.stronglyMeasurable_mk.aestronglyMeasurable.indicator hs
  have hM' : ∀ᵐ x ∂μ.restrict s, |hgm.mk g x| ≤ M := by
    filter_upwards [hM, hgm.ae_eq_mk] with x hx hxeq
    rwa [← hxeq]
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  have hg₀_bdd : ∀ᵐ x ∂μ, |g₀ x| ≤ max M 0 := by
    rw [ae_restrict_iff' hs] at hM'
    filter_upwards [hM'] with x hx
    by_cases hxs : x ∈ s
    · simp only [g₀, indicator_of_mem hxs]
      exact (hx hxs).trans (le_max_left _ _)
    · simp [g₀, hxs, hM_nn]
  have hlim := h.2.2 g₀ hg₀_meas ⟨max M 0, hg₀_bdd⟩
  have hEq : ∀ v : α → ℝ, (∫ x, v x * g₀ x ∂μ) = ∫ x in s, v x * g x ∂μ := by
    intro v
    rw [show (fun x ↦ v x * g₀ x) = s.indicator (fun x ↦ v x * hgm.mk g x) by
      ext x; by_cases hx : x ∈ s <;> simp [g₀, hx], integral_indicator hs]
    exact integral_congr_ae (hgm.ae_eq_mk.mono fun x hx ↦ by dsimp only; rw [hx])
  simpa only [hEq] using hlim

/-- Strong $L^1$ convergence implies weak $L^1$ convergence. -/
lemma tendstoWeakL1_of_strong_L1 {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ}
    (hu : ∀ n, Integrable (u n) μ) (hf : Integrable f μ)
    (hstrong : Tendsto (fun n ↦ ∫ x, |u n x - f x| ∂μ) atTop (𝓝 0)) :
    TendstoWeakL1 μ u f := by
  refine ⟨hu, hf, fun g hgm ⟨M, hM⟩ ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM' : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hstrong) (ε / max M 1) (div_pos hε hM')
  refine ⟨N, fun n hn ↦ ?_⟩
  have hg_int : ∀ v : α → ℝ, Integrable v μ →
      Integrable (fun x ↦ v x * g x) μ := fun v hv ↦ by
    refine ((hv.norm).const_mul (max M 1)).mono' (hv.aestronglyMeasurable.mul hgm) ?_
    filter_upwards [hM] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hx.trans ((le_max_left M 1))) (abs_nonneg _)
  rw [Real.dist_eq, ← integral_sub (hg_int _ (hu n)) (hg_int _ hf)]
  have hle : |∫ x, (u n x * g x - f x * g x) ∂μ| ≤ max M 1 * ∫ x, |u n x - f x| ∂μ := by
    calc |∫ x, (u n x * g x - f x * g x) ∂μ|
        ≤ ∫ x, |u n x * g x - f x * g x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, max M 1 * |u n x - f x| ∂μ := by
          refine integral_mono_ae ((hg_int _ (hu n)).sub (hg_int _ hf)).abs
            (((hu n).sub hf).abs.const_mul _) ?_
          filter_upwards [hM] with x hx
          rw [← sub_mul, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left M 1)) (abs_nonneg _)
      _ = max M 1 * ∫ x, |u n x - f x| ∂μ := integral_const_mul _ _
  have hNn : ∫ x, |u n x - f x| ∂μ < ε / max M 1 := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at this
    exact this
  calc |∫ x, (u n x * g x - f x * g x) ∂μ|
      ≤ max M 1 * ∫ x, |u n x - f x| ∂μ := hle
    _ < max M 1 * (ε / max M 1) := mul_lt_mul_of_pos_left hNn hM'
    _ = ε := mul_div_cancel₀ ε hM'.ne'

/-- Weak $L^1$ limits preserve almost-everywhere nonnegativity. -/
lemma TendstoWeakL1.ae_nonneg {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ}
    (h : TendstoWeakL1 μ u f) (hnn : ∀ n, 0 ≤ᵐ[μ] u n) : 0 ≤ᵐ[μ] f := by
  let f₀ := h.2.1.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := h.2.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfeq : f =ᵐ[μ] f₀ := h.2.1.aestronglyMeasurable.ae_eq_mk
  let s : Set α := {x | f₀ x < 0}
  have hs : MeasurableSet s := measurableSet_lt hf₀_meas measurable_const
  have hlim := h.tendsto_setIntegral hs
  have hge : 0 ≤ ∫ x in s, f x ∂μ :=
    ge_of_tendsto hlim (Eventually.of_forall fun n ↦
      integral_nonneg_of_ae (ae_restrict_of_ae (hnn n)))
  have hle : ∫ x in s, (-f₀ x) ∂μ ≤ 0 := by
    have heq : (∫ x in s, (-f₀ x) ∂μ) = -(∫ x in s, f x ∂μ) := by
      rw [integral_neg, integral_congr_ae (ae_restrict_of_ae hfeq)]
    linarith
  have hneg_nn : 0 ≤ᵐ[μ.restrict s] fun x ↦ -f₀ x := by
    change ∀ᵐ x ∂μ.restrict s, 0 ≤ -f₀ x
    rw [ae_restrict_iff' hs]
    exact Eventually.of_forall fun x hx ↦ neg_nonneg.mpr (le_of_lt hx)
  have hneg_int : IntegrableOn (fun x ↦ -f₀ x) s μ := (h.2.1.congr hfeq).neg.integrableOn
  have hzero : (∫ x in s, (-f₀ x) ∂μ) = 0 := le_antisymm hle (integral_nonneg_of_ae hneg_nn)
  have hae0 : ∀ᵐ x ∂μ.restrict s, -f₀ x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hneg_nn hneg_int).mp hzero
  rw [ae_restrict_iff' hs] at hae0
  filter_upwards [hfeq, hae0] with x hxeq hx0
  dsimp only [Pi.zero_apply]
  rw [hxeq]
  by_contra hlt
  push Not at hlt
  have : -f₀ x = 0 := hx0 hlt
  linarith

/-- Weak $L^1$ limits preserve almost-everywhere inequalities. -/
lemma TendstoWeakL1.ae_le {μ : Measure α} {u v : ℕ → α → ℝ} {f g : α → ℝ}
    (hu : TendstoWeakL1 μ u f) (hv : TendstoWeakL1 μ v g) (hle : ∀ n, u n ≤ᵐ[μ] v n) :
    f ≤ᵐ[μ] g := by
  have hsub : TendstoWeakL1 μ (fun n x ↦ v n x - u n x) (fun x ↦ g x - f x) := by
    refine ⟨fun n ↦ (hv.1 n).sub (hu.1 n), hv.2.1.sub hu.2.1, fun w hwm ⟨M, hM⟩ ↦ ?_⟩
    have hint : ∀ z : α → ℝ, Integrable z μ →
        Integrable (fun x ↦ z x * w x) μ := fun z hz ↦ by
      refine ((hz.norm).const_mul (max M 0)).mono' (hz.aestronglyMeasurable.mul hwm) ?_
      filter_upwards [hM] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left _ _)) (abs_nonneg _)
    have h1 := (hv.2.2 w hwm ⟨M, hM⟩).sub (hu.2.2 w hwm ⟨M, hM⟩)
    convert h1 using 1
    · ext n; simp_rw [sub_mul]
      exact integral_sub (hint _ (hv.1 n)) (hint _ (hu.1 n))
    · congr 1; simp_rw [sub_mul]
      exact integral_sub (hint _ hv.2.1) (hint _ hu.2.1)
  filter_upwards [hsub.ae_nonneg (fun n ↦ (hle n).mono fun x hx ↦ sub_nonneg.mpr hx)] with x hx
  dsimp only [Pi.zero_apply] at hx
  linarith

/-- Weak $L^1$ Fatou lemma against an arbitrary nonnegative measurable weight `w` (possibly
unbounded): if `u n ≥ 0`, `u n ⇀ f`, and `∫ w * u n ≤ C` for all `n`, then `w * f` is
integrable with `∫ w * f ≤ C`. -/
lemma TendstoWeakL1.integrable_mul_and_integral_le {μ : Measure α} {u : ℕ → α → ℝ}
    {f w : α → ℝ}
    (h : TendstoWeakL1 μ u f) (hnn : ∀ n, 0 ≤ᵐ[μ] u n)
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x)
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hbound : ∀ n, Integrable (fun x ↦ w x * u n x) μ ∧ (∫ x, w x * u n x ∂μ) ≤ C) :
    Integrable (fun x ↦ w x * f x) μ ∧ (∫ x, w x * f x ∂μ) ≤ C := by
  have hf_nn : 0 ≤ᵐ[μ] f := h.ae_nonneg hnn
  have htrunc : ∀ k : ℕ, (∫ x, f x * min (w x) (k : ℝ) ∂μ) ≤ C := by
    intro k
    have hlim := h.2.2 (fun x ↦ min (w x) (k : ℝ))
      (hw_meas.min measurable_const).aestronglyMeasurable
      ⟨(k : ℝ), Eventually.of_forall fun x ↦ by
        rw [abs_of_nonneg (le_min (hw_nn x) (Nat.cast_nonneg k))]
        exact min_le_right _ _⟩
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hle : (∫ x, u n x * min (w x) (k : ℝ) ∂μ) ≤ ∫ x, w x * u n x ∂μ := by
      refine integral_mono_ae ?_ (hbound n).1 ?_
      · refine ((h.1 n).norm.const_mul (k : ℝ)).mono'
          ((h.1 n).aestronglyMeasurable.mul (hw_meas.min measurable_const).aestronglyMeasurable) ?_
        filter_upwards [hnn n] with x hxu
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg hxu,
          abs_of_nonneg (le_min (hw_nn x) (Nat.cast_nonneg k)), mul_comm]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) hxu
      · filter_upwards [hnn n] with x hxu
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) hxu
    exact hle.trans (hbound n).2
  have hlint_le : (∫⁻ x, ENNReal.ofReal (w x * f x) ∂μ) ≤ ENNReal.ofReal C := by
    have hsup : (fun x ↦ ENNReal.ofReal (w x * f x)) =ᵐ[μ]
        fun x ↦ ⨆ k : ℕ, ENNReal.ofReal (min (w x) (k : ℝ) * f x) := by
      filter_upwards [hf_nn] with x hfx
      apply le_antisymm
      · obtain ⟨k, hk⟩ := exists_nat_ge (w x)
        exact le_iSup_of_le k (by rw [min_eq_left hk])
      · exact iSup_le fun k ↦ ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hfx)
    rw [lintegral_congr_ae hsup, lintegral_iSup']
    · refine iSup_le fun k ↦ ?_
      have hfk_int : Integrable (fun x ↦ min (w x) (k : ℝ) * f x) μ := by
        refine (h.2.1.norm.const_mul (k : ℝ)).mono'
          ((hw_meas.min measurable_const).aestronglyMeasurable.mul h.2.1.aestronglyMeasurable) ?_
        filter_upwards [hf_nn] with x hfx
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg hfx,
          abs_of_nonneg (le_min (hw_nn x) (Nat.cast_nonneg k))]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) hfx
      rw [← ofReal_integral_eq_lintegral_ofReal hfk_int
        (hf_nn.mono fun x hfx ↦ mul_nonneg (le_min (hw_nn x) (Nat.cast_nonneg k)) hfx)]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa only [mul_comm] using htrunc k
    · intro k
      exact ((hw_meas.min measurable_const).aestronglyMeasurable.mul
        h.2.1.aestronglyMeasurable).aemeasurable.ennreal_ofReal
    · filter_upwards [hf_nn] with x hfx a b hab
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min_left (w x) (Nat.cast_le.mpr hab)) hfx)
  have hwf_int : Integrable (fun x ↦ w x * f x) μ := by
    refine ⟨hw_meas.aestronglyMeasurable.mul h.2.1.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun x ↦ ‖w x * f x‖ₑ) =ᵐ[μ] fun x ↦ ENNReal.ofReal (w x * f x) := by
      filter_upwards [hf_nn] with x hfx
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (hw_nn x) hfx)]
    rw [lintegral_congr_ae heq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hwf_int, ?_⟩
  have h1 : ENNReal.ofReal (∫ x, w x * f x ∂μ) ≤ ENNReal.ofReal C := by
    rw [ofReal_integral_eq_lintegral_ofReal hwf_int
      (hf_nn.mono fun x hfx ↦ mul_nonneg (hw_nn x) hfx)]
    exact hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp h1

/-- Weak $L^1$ convergence against a vector-valued function `v` controlled by a uniform
second-moment bound `∫ ‖v‖² u_n ≤ C`. -/
lemma TendstoWeakL1.tendsto_integral_smul_of_sq_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ}
    {v : α → E} (h : TendstoWeakL1 μ u f) (hnn : ∀ n, 0 ≤ᵐ[μ] u n)
    (hv_meas : Measurable v)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n,
      Integrable (fun x ↦ ‖v x‖ ^ 2 * u n x) μ ∧ (∫ x, ‖v x‖ ^ 2 * u n x ∂μ) ≤ C) :
    Integrable (fun x ↦ f x • v x) μ ∧
      Tendsto (fun n ↦ ∫ x, u n x • v x ∂μ) atTop (𝓝 (∫ x, f x • v x ∂μ)) := by
  have hf_nn : 0 ≤ᵐ[μ] f := h.ae_nonneg hnn
  have hsq := h.integrable_mul_and_integral_le hnn (hv_meas.norm.pow_const 2)
    (fun x ↦ sq_nonneg _) hC hbound
  have hint_smul : ∀ (z : α → ℝ), Integrable z μ →
      Integrable (fun x ↦ ‖v x‖ ^ 2 * z x) μ →
      0 ≤ᵐ[μ] z → Integrable (fun x ↦ z x • v x) μ := fun z hz hsqz hznn ↦ by
    refine (hz.add hsqz).mono' (hz.aestronglyMeasurable.smul hv_meas.aestronglyMeasurable) ?_
    filter_upwards [hznn] with x hzx
    dsimp only [Pi.zero_apply, Pi.add_apply] at hzx ⊢
    rw [norm_smul, Real.norm_of_nonneg hzx]
    have : ‖v x‖ ≤ 1 + ‖v x‖ ^ 2 := by nlinarith [norm_nonneg (v x)]
    nlinarith
  have hf_smul : Integrable (fun x ↦ f x • v x) μ := hint_smul f h.2.1 hsq.1 hf_nn
  refine ⟨hf_smul, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max 1 (4 * (C + 1) / ε)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCR : C / R ≤ ε / 4 := by
    rw [div_le_iff₀ hR_pos]
    have hR2 : 4 * (C + 1) / ε ≤ R := le_max_right _ _
    have h1 : 4 * (C + 1) ≤ R * ε := (div_le_iff₀ hε).mp hR2
    linarith
  let s : Set α := {x | ‖v x‖ ≤ R}
  have hs : MeasurableSet s := measurableSet_le hv_meas.norm measurable_const
  -- Convergence on `s` via finite-dimensional basis coordinates
  have hconv_s :
      Tendsto (fun n ↦ ∫ x in s, u n x • v x ∂μ) atTop (𝓝 (∫ x in s, f x • v x ∂μ)) := by
    let b := Module.finBasis ℝ E
    let e := b.equivFun.toContinuousLinearEquiv
    have hcoord : ∀ i, Tendsto (fun n ↦ e (∫ x in s, u n x • v x ∂μ) i) atTop
        (𝓝 (e (∫ x in s, f x • v x ∂μ) i)) := by
      intro i
      let φ : E →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) i).comp e.toContinuousLinearMap
      have hφ_int : ∀ (z : α → ℝ), Integrable (fun x ↦ z x • v x) μ →
          e (∫ x in s, z x • v x ∂μ) i =
            ∫ x, z x * s.indicator (fun x ↦ φ (v x)) x ∂μ := by
        intro z hz
        change φ (∫ x in s, z x • v x ∂μ) = _
        rw [← φ.integral_comp_comm hz.integrableOn, ← integral_indicator hs]
        congr 1; ext x
        by_cases hx : x ∈ s <;> simp [hx, map_smul, smul_eq_mul]
      have hφ_bdd : ∃ M, ∀ᵐ x ∂μ, |s.indicator (fun x ↦ φ (v x)) x| ≤ M := by
        refine ⟨‖φ‖ * R, Eventually.of_forall fun x ↦ ?_⟩
        by_cases hx : x ∈ s
        · rw [indicator_of_mem hx, ← Real.norm_eq_abs]
          exact (φ.le_opNorm (v x)).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg φ))
        · rw [indicator_of_notMem hx, abs_zero]
          exact mul_nonneg (norm_nonneg φ) hR_pos.le
      have hlim := h.2.2 (s.indicator (fun x ↦ φ (v x)))
        ((φ.continuous.measurable.comp hv_meas).aestronglyMeasurable.indicator hs) hφ_bdd
      simpa only [hφ_int _ (hint_smul _ (h.1 _) (hbound _).1 (hnn _)),
        hφ_int _ hf_smul] using hlim
    have hrepr : Tendsto (fun n ↦ e (∫ x in s, u n x • v x ∂μ)) atTop
        (𝓝 (e (∫ x in s, f x • v x ∂μ))) :=
      tendsto_pi_nhds.mpr hcoord
    have hcomp := (e.symm.continuous.tendsto _).comp hrepr
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hcomp
  -- Tail bound on `sᶜ`
  have htail : ∀ (z : α → ℝ), 0 ≤ᵐ[μ] z → Integrable (fun x ↦ z x • v x) μ →
      Integrable (fun x ↦ ‖v x‖ ^ 2 * z x) μ →
      (∫ x, ‖v x‖ ^ 2 * z x ∂μ) ≤ C →
      ‖∫ x in sᶜ, z x • v x ∂μ‖ ≤ C / R := by
    intro z hznn hzsmul hsqz hCz
    calc ‖∫ x in sᶜ, z x • v x ∂μ‖
        ≤ ∫ x in sᶜ, ‖z x • v x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in sᶜ, (‖v x‖ ^ 2 * z x) / R ∂μ := by
          refine integral_mono_ae hzsmul.norm.integrableOn (hsqz.div_const R).integrableOn ?_
          change ∀ᵐ x ∂μ.restrict sᶜ, ‖z x • v x‖ ≤ ‖v x‖ ^ 2 * z x / R
          rw [ae_restrict_iff' hs.compl]
          filter_upwards [hznn] with x hzx hxs
          dsimp only [Pi.zero_apply] at hzx
          have hvR : R < ‖v x‖ := not_le.mp hxs
          rw [norm_smul, Real.norm_of_nonneg hzx, le_div_iff₀ hR_pos]
          nlinarith [norm_nonneg (v x), mul_nonneg hzx (norm_nonneg (v x))]
      _ = (∫ x in sᶜ, ‖v x‖ ^ 2 * z x ∂μ) / R := integral_div R _
      _ ≤ (∫ x, ‖v x‖ ^ 2 * z x ∂μ) / R := div_le_div_of_nonneg_right
          (setIntegral_le_integral hsqz
            (hznn.mono fun x hzx ↦ mul_nonneg (sq_nonneg _) hzx)) hR_pos.le
      _ ≤ C / R := div_le_div_of_nonneg_right hCz hR_pos.le
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv_s) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hun_smul : Integrable (fun x ↦ u n x • v x) μ :=
    hint_smul _ (h.1 n) (hbound n).1 (hnn n)
  have hsplit_u : (∫ x, u n x • v x ∂μ) =
      (∫ x in s, u n x • v x ∂μ) + ∫ x in sᶜ, u n x • v x ∂μ :=
    (integral_add_compl hs hun_smul).symm
  have hsplit_f : (∫ x, f x • v x ∂μ) =
      (∫ x in s, f x • v x ∂μ) + ∫ x in sᶜ, f x • v x ∂μ :=
    (integral_add_compl hs hf_smul).symm
  rw [dist_eq_norm, hsplit_u, hsplit_f]
  have hdiff : ((∫ x in s, u n x • v x ∂μ) + ∫ x in sᶜ, u n x • v x ∂μ) -
      ((∫ x in s, f x • v x ∂μ) + ∫ x in sᶜ, f x • v x ∂μ) =
      ((∫ x in s, u n x • v x ∂μ) - ∫ x in s, f x • v x ∂μ) +
        (∫ x in sᶜ, u n x • v x ∂μ) - ∫ x in sᶜ, f x • v x ∂μ := by abel
  rw [hdiff]
  have h1 : ‖(∫ x in s, u n x • v x ∂μ) - ∫ x in s, f x • v x ∂μ‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN n hn
  have h2 := htail (u n) (hnn n) hun_smul (hbound n).1 (hbound n).2
  have h3 := htail f hf_nn hf_smul hsq.1 hsq.2
  calc ‖((∫ x in s, u n x • v x ∂μ) - ∫ x in s, f x • v x ∂μ) +
          (∫ x in sᶜ, u n x • v x ∂μ) - ∫ x in sᶜ, f x • v x ∂μ‖
      ≤ ‖((∫ x in s, u n x • v x ∂μ) - ∫ x in s, f x • v x ∂μ) +
          (∫ x in sᶜ, u n x • v x ∂μ)‖ + ‖∫ x in sᶜ, f x • v x ∂μ‖ :=
          norm_sub_le _ _
    _ ≤ ‖(∫ x in s, u n x • v x ∂μ) - ∫ x in s, f x • v x ∂μ‖ +
          ‖∫ x in sᶜ, u n x • v x ∂μ‖ + ‖∫ x in sᶜ, f x • v x ∂μ‖ := by
          gcongr; exact norm_add_le _ _
    _ < ε / 2 + C / R + C / R := by linarith
    _ ≤ ε := by linarith

/-- De la Vallée Poussin criterion: a uniform $L \log L$ bound implies uniform
equi-integrability. -/
lemma unifEquiIntegrable_of_llogl_bound {μ : Measure α} {u : ℕ → α → ℝ} {C : ℝ}
    (hu_int : ∀ n, Integrable (u n) μ)
    (hlog_int : ∀ n, Integrable (fun x ↦ |u n x| * |Real.log (|u n x|)|) μ)
    (hbound : ∀ n, (∫ x, |u n x| * |Real.log (|u n x|)| ∂μ) ≤ C) :
    UnifEquiIntegrable μ u := by
  intro ε hε
  let M : ℝ := max 2 (Real.exp (2 * max C 1 / ε))
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hlogM_ge : 2 * max C 1 / ε ≤ Real.log M := by
    rw [← Real.log_exp (2 * max C 1 / ε)]
    exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have hC_div : C / Real.log M ≤ ε / 2 := by
    have h1 : C ≤ max C 1 := le_max_left _ _
    have h2 : max C 1 / Real.log M ≤ ε / 2 := by
      rw [div_le_iff₀ hlogM_pos]
      have h3 : 2 * max C 1 ≤ Real.log M * ε := (div_le_iff₀ hε).mp hlogM_ge
      linarith
    exact (div_le_div_of_nonneg_right h1 hlogM_pos.le).trans h2
  refine ⟨ε / (2 * M), by positivity, fun n s hs hμs ↦ ?_⟩
  have hμs_real : μ.real s ≤ ε / (2 * M) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hμs
  have hpt : ∀ x, |u n x| ≤ M + |u n x| * |Real.log (|u n x|)| / Real.log M := by
    intro x
    rcases le_or_gt |u n x| M with hle | hgt
    · have hnn : 0 ≤ |u n x| * |Real.log (|u n x|)| / Real.log M :=
        div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hlogM_pos.le
      linarith
    · have hlog_ge : Real.log M ≤ |Real.log (|u n x|)| := by
        have h1 : Real.log M ≤ Real.log |u n x| := Real.log_le_log hM_pos hgt.le
        rw [abs_of_nonneg (hlogM_pos.le.trans h1)]
        exact h1
      have h2 : |u n x| ≤ |u n x| * |Real.log (|u n x|)| / Real.log M := by
        rw [le_div_iff₀ hlogM_pos]
        exact mul_le_mul_of_nonneg_left hlog_ge (abs_nonneg _)
      linarith
  have hfin : μ s < ⊤ := hμs.trans_lt ENNReal.ofReal_lt_top
  have hconst_int : IntegrableOn (fun _ : α ↦ M) s μ := integrableOn_const hfin.ne
  have hdom_int :
      IntegrableOn (fun x ↦ M + |u n x| * |Real.log (|u n x|)| / Real.log M) s μ :=
    hconst_int.add ((hlog_int n).div_const (Real.log M)).integrableOn
  calc ∫ x in s, |u n x| ∂μ
      ≤ ∫ x in s, (M + |u n x| * |Real.log (|u n x|)| / Real.log M) ∂μ :=
        integral_mono (hu_int n).norm.integrableOn hdom_int hpt
    _ = (∫ _ in s, M ∂μ) +
          ∫ x in s, |u n x| * |Real.log (|u n x|)| / Real.log M ∂μ :=
        integral_add hconst_int ((hlog_int n).div_const (Real.log M)).integrableOn
    _ = μ.real s * M + (∫ x in s, |u n x| * |Real.log (|u n x|)| ∂μ) / Real.log M := by
        rw [setIntegral_const, smul_eq_mul, integral_div]
    _ ≤ (ε / (2 * M)) * M + C / Real.log M := by
        gcongr
        exact (setIntegral_le_integral (hlog_int n) (Eventually.of_forall fun _ ↦
          mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans (hbound n)
    _ ≤ ε / 2 + ε / 2 := by
        have hM_cancel : ε / (2 * M) * M = ε / 2 := by field_simp
        linarith
    _ = ε := add_halves ε

/-- **Dunford–Pettis sequential weak $L^1$ compactness on a finite measure space.** -/
theorem exists_subseq_tendstoWeakL1_of_finite {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → α → ℝ} {C : ℝ}
    (hu_int : ∀ n, Integrable (u n) μ)
    (hu_bdd : ∀ n, (∫ x, |u n x| ∂μ) ≤ C)
    (hu_equi : UnifEquiIntegrable μ u) :
    ∃ (f : α → ℝ) (φ : ℕ → ℕ),
      Measurable f ∧ StrictMono φ ∧ TendstoWeakL1 μ (u ∘ φ) f := by
  let U : ℕ → Lp ℝ 1 μ := fun n ↦ (hu_int n).toL1 (u n)
  let A : Set (Lp ℝ 1 μ) := Set.range U
  have hA_bdd : Bornology.IsBounded A := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [L1.norm_eq_integral_norm]
    have heq : (∫ x, ‖(U n : α → ℝ) x‖ ∂μ) = ∫ x, |u n x| ∂μ :=
      integral_congr_ae ((hu_int n).coeFn_toL1.mono fun x hx ↦ by
        dsimp only; rw [hx, Real.norm_eq_abs])
    rw [heq]
    exact (hu_bdd n).trans (le_max_left _ _)
  have hA_equi : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ g ∈ A, ∀ s, MeasurableSet s →
      μ s ≤ ENNReal.ofReal δ → ∫ x in s, ‖(g : α → ℝ) x‖ ∂μ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδu⟩ := hu_equi ε hε
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨n, rfl⟩ s hs hμs
    have heq : (∫ x in s, ‖(U n : α → ℝ) x‖ ∂μ) = ∫ x in s, |u n x| ∂μ :=
      integral_congr_ae (ae_restrict_of_ae ((hu_int n).coeFn_toL1.mono fun x hx ↦ by
        dsimp only; rw [hx, Real.norm_eq_abs]))
    rw [heq]
    exact hδu n s hs hμs
  have hK : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' A)) :=
    (Lp.isCompact_closure_toWeakSpace_iff_isBounded_and_forall_setIntegral_le).mpr
      ⟨hA_bdd, hA_equi⟩
  obtain ⟨F, φ, hφ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK
    (u := U) (fun n ↦ mem_range_self n)
  let f : α → ℝ := (L1.integrable_coeFn F).aestronglyMeasurable.mk (F : α → ℝ)
  have hf_meas : Measurable f :=
    (L1.integrable_coeFn F).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf_ae : (F : α → ℝ) =ᵐ[μ] f := (L1.integrable_coeFn F).aestronglyMeasurable.ae_eq_mk
  refine ⟨f, φ, hf_meas, hφ, fun n ↦ hu_int (φ n), (L1.integrable_coeFn F).congr hf_ae, ?_⟩
  intro g hgm ⟨M, hM⟩
  have hg_mem : MemLp g ∞ μ :=
    memLp_top_of_bound hgm M (hM.mono fun x hx ↦ by rwa [Real.norm_eq_abs])
  let G : Lp ℝ ∞ μ := hg_mem.toLp g
  have hdual := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim)
    (Lp.toDual ℝ μ ∞ 1 G)
  have heval_U : ∀ n, Lp.toDual ℝ μ ∞ 1 G (U (φ n)) = ∫ x, u (φ n) x * g x ∂μ := fun n ↦ by
    rw [Lp.toDual_apply]
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp, (hu_int (φ n)).coeFn_toL1] with x hGx hUx
    rw [hGx, hUx, mul_comm]
  have heval_F : Lp.toDual ℝ μ ∞ 1 G F = ∫ x, f x * g x ∂μ := by
    rw [Lp.toDual_apply]
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp, hf_ae] with x hGx hFx
    rw [hGx, hFx, mul_comm]
  simpa only [Function.comp_apply, heval_U, heval_F] using hdual

/-- **Dunford–Pettis sequential weak $L^1$ compactness on a $\sigma$-finite measure space** via an
exhaustion by finite-measure sets with uniform tightness. -/
theorem exists_subseq_tendstoWeakL1_of_exhaustion {μ : Measure α}
    {B : ℕ → Set α} (hB_meas : ∀ k, MeasurableSet (B k)) (hB_mono : Monotone B)
    (hB_fin : ∀ k, μ (B k) < ⊤) (hB_univ : ⋃ k, B k = Set.univ)
    {u : ℕ → α → ℝ} {C : ℝ}
    (hu_int : ∀ n, Integrable (u n) μ)
    (hu_bdd : ∀ n, (∫ x, |u n x| ∂μ) ≤ C)
    (hu_equi : ∀ k, UnifEquiIntegrable (μ.restrict (B k)) u)
    (hu_tight : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n, (∫ x in (B k)ᶜ, |u n x| ∂μ) ≤ ε) :
    ∃ (f : α → ℝ) (φ : ℕ → ℕ),
      Measurable f ∧ StrictMono φ ∧ TendstoWeakL1 μ (u ∘ φ) f := by
  have hfin_inst : ∀ k, IsFiniteMeasure (μ.restrict (B k)) :=
    fun k ↦ ⟨by simp [hB_fin k]⟩
  -- Diagonal extraction across `B k`
  let P : ℕ → (ℕ → ℕ) → Prop := fun k ψ ↦
    ∃ f_k : α → ℝ, Measurable f_k ∧ TendstoWeakL1 (μ.restrict (B k)) (u ∘ ψ) f_k
  have hstep : ∀ k (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (φ ∘ ψ) := by
    intro k φ _
    have _ : IsFiniteMeasure (μ.restrict (B k)) := hfin_inst k
    obtain ⟨f_k, ψ, hfm, hψ, hlim⟩ := exists_subseq_tendstoWeakL1_of_finite
      (μ := μ.restrict (B k)) (u := u ∘ φ) (C := C)
      (fun n ↦ (hu_int (φ n)).integrableOn)
      (fun n ↦ (setIntegral_le_integral (hu_int (φ n)).abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans (hu_bdd (φ n)))
      (fun ε hε ↦ by
        obtain ⟨δ, hδ, hδu⟩ := hu_equi k ε hε
        exact ⟨δ, hδ, fun n s hs hμs ↦ hδu (φ n) s hs hμs⟩)
    exact ⟨ψ, hψ, f_k, hfm, hlim⟩
  have htail : ∀ k (φ₁ φ₂ : ℕ → ℕ), P k φ₁ →
      (∃ (N : ℕ) (θ : ℕ → ℕ),
        Tendsto θ atTop atTop ∧ ∀ n, N ≤ n → φ₂ n = φ₁ (θ n)) →
      P k φ₂ := by
    rintro k φ₁ φ₂ ⟨f_k, hfm, hlim⟩ htl
    refine ⟨f_k, hfm, fun n ↦ (hu_int (φ₂ n)).integrableOn, hlim.2.1, fun g hgm hgb ↦ ?_⟩
    exact tendsto_comp_of_eventually_eq_comp
      (u := fun m ↦ ∫ x in B k, u m x * g x ∂μ) (hlim.2.2 g hgm hgb) htl
  obtain ⟨Φ, hΦ, hP⟩ := exists_strictMono_diagonal hstep htail
  choose fk hfk_meas hfk_lim using hP
  -- Consistency: `fk k =ᵐ fk l` on `B k` for `k ≤ l`
  have hcompat : ∀ k l, k ≤ l → fk k =ᵐ[μ.restrict (B k)] fk l := by
    intro k l hkl
    have _ : IsFiniteMeasure (μ.restrict (B k)) := hfin_inst k
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ ↦ (hfk_lim k).2.1.integrableOn)
      (fun s _ _ ↦ ((hfk_lim l).2.1.mono_measure
        (Measure.restrict_mono (hB_mono hkl) le_rfl)).integrableOn) ?_
    intro s hs _
    have h1 := (hfk_lim k).tendsto_setIntegral hs
    have h2 := ((hfk_lim l).restrict (hB_meas k)).tendsto_setIntegral hs
    have hrestr : (μ.restrict (B l)).restrict (B k) = μ.restrict (B k) :=
      Measure.restrict_restrict_of_subset (hB_mono hkl)
    rw [hrestr] at h2
    exact tendsto_nhds_unique h1 h2
  -- Glue into a single measurable function `f` using disjoint shells `D k`
  let D : ℕ → Set α := fun k ↦ Nat.casesOn k (B 0) (fun j ↦ B (j + 1) \ B j)
  have hD_meas : ∀ k, MeasurableSet (D k) := fun k ↦ by
    cases k with
    | zero => exact hB_meas 0
    | succ j => exact (hB_meas (j + 1)).diff (hB_meas j)
  have hD_sub : ∀ k, D k ⊆ B k := fun k ↦ by
    cases k with
    | zero => exact Subset.rfl
    | succ j => exact sdiff_subset
  have hD_disj : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    cases j with
    | zero => omega
    | succ m =>
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxm
      exact hxm.2 (hB_mono (Nat.lt_succ_iff.mp hlt) (hD_sub i hxi))
  let f : α → ℝ := fun x ↦ ∑' k : ℕ, (D k).indicator (fk k) x
  have hf_meas : Measurable f := by
    classical
    have hfin_sum : ∀ x,
        f x = (D (Nat.find (mem_iUnion.mp (hB_univ.symm ▸ mem_univ x)))).indicator
          (fk (Nat.find (mem_iUnion.mp (hB_univ.symm ▸ mem_univ x)))) x := by
      intro x
      let k₀ := Nat.find (mem_iUnion.mp (hB_univ.symm ▸ mem_univ x))
      have hk₀ : x ∈ D k₀ := by
        have hmem : x ∈ B k₀ := Nat.find_spec (mem_iUnion.mp (hB_univ.symm ▸ mem_univ x))
        cases hk : k₀ with
        | zero => simpa [D, hk] using hmem
        | succ j =>
          refine ⟨by simpa [hk] using hmem, ?_⟩
          have hmin : ¬ x ∈ B j := Nat.find_min (mem_iUnion.mp (hB_univ.symm ▸ mem_univ x))
            (by omega)
          exact hmin
      refine tsum_eq_single k₀ fun j hj ↦ ?_
      have hnot : x ∉ D j := fun hxj ↦ Set.disjoint_left.mp (hD_disj hj) hxj hk₀
      exact indicator_of_notMem hnot _
    have hlim_pt : ∀ x, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (D k).indicator (fk k) x)
        atTop (𝓝 (f x)) := fun x ↦ by
      let k₀ := Nat.find (mem_iUnion.mp (hB_univ.symm ▸ mem_univ x))
      have hk₀ : x ∈ D k₀ := by
        have hmem : x ∈ B k₀ := Nat.find_spec (mem_iUnion.mp (hB_univ.symm ▸ mem_univ x))
        cases hk : k₀ with
        | zero => simpa [D, hk] using hmem
        | succ j =>
          exact ⟨by simpa [hk] using hmem,
            Nat.find_min (mem_iUnion.mp (hB_univ.symm ▸ mem_univ x)) (by omega)⟩
      refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦ ?_
      rw [hfin_sum x, Finset.sum_eq_single k₀]
      · intro j _ hj
        exact indicator_of_notMem (fun hxj ↦ Set.disjoint_left.mp (hD_disj hj) hxj hk₀) _
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    exact measurable_of_tendsto_metrizable
      (fun N ↦ Finset.measurable_sum _ fun k _ ↦ (hfk_meas k).indicator (hD_meas k))
      (tendsto_pi_nhds.mpr hlim_pt)
  -- `f =ᵐ fk k` on `B k`
  have hf_eq_fk : ∀ k, f =ᵐ[μ.restrict (B k)] fk k := by
    intro k
    have hBk_eq : B k = ⋃ j ∈ Finset.range (k + 1), D j := by
      ext x
      simp only [mem_iUnion, Finset.mem_range]
      constructor
      · intro hx
        classical
        let k₀ := Nat.find (⟨k, hx⟩ : ∃ j, x ∈ B j)
        have hk₀_le : k₀ ≤ k := Nat.find_min' ⟨k, hx⟩ hx
        refine ⟨k₀, by omega, ?_⟩
        have hmem : x ∈ B k₀ := Nat.find_spec (⟨k, hx⟩ : ∃ j, x ∈ B j)
        cases hk : k₀ with
        | zero => simpa [D, hk] using hmem
        | succ m =>
          exact ⟨by simpa [hk] using hmem,
            Nat.find_min (⟨k, hx⟩ : ∃ j, x ∈ B j) (by omega)⟩
      · rintro ⟨j, hj, hxj⟩
        exact hB_mono (by omega) (hD_sub j hxj)
    have hpieces : ∀ j ∈ Finset.range (k + 1), f =ᵐ[μ.restrict (D j)] fk k := by
      intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : f =ᵐ[μ.restrict (D j)] fk j := by
        change ∀ᵐ x ∂μ.restrict (D j), f x = fk j x
        rw [ae_restrict_iff' (hD_meas j)]
        refine Eventually.of_forall fun x hxj ↦ ?_
        have heq : f x = (D j).indicator (fk j) x :=
          tsum_eq_single j fun m hm ↦
            indicator_of_notMem (fun hxm ↦ Set.disjoint_left.mp (hD_disj hm) hxm hxj) _
        rw [heq, indicator_of_mem hxj]
      have h2 : fk j =ᵐ[μ.restrict (D j)] fk k :=
        ae_restrict_of_ae_restrict_of_subset (hD_sub j) (hcompat j k hj_le)
      exact h1.trans h2
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' (hB_meas k), hBk_eq]
    rw [Set.inter_iUnion₂]
    refine (measure_biUnion_null_iff (Set.to_countable _)).mpr fun j hj ↦ ?_
    have hp := hpieces j hj
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' (hD_meas j)] at hp
    simpa only [Set.inter_comm] using hp
  -- Show `f` is globally integrable with `∫ |f| ≤ C`
  have hf_Bk_le : ∀ k, (∫ x in B k, |f x| ∂μ) ≤ C := by
    intro k
    have hlim_k := (hfk_lim k).congr_limit (hf_eq_fk k).symm
    let sgn : α → ℝ := fun x ↦ if 0 ≤ f x then 1 else -1
    have hsgn_meas : Measurable sgn :=
      Measurable.ite (measurableSet_le measurable_const hf_meas) measurable_const measurable_const
    have hlim_abs := hlim_k.2.2 sgn hsgn_meas.aestronglyMeasurable
      ⟨1, Eventually.of_forall fun x ↦ by dsimp only [sgn]; split_ifs <;> simp⟩
    have hf_sgn : (∫ x in B k, f x * sgn x ∂μ) = ∫ x in B k, |f x| ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [sgn]; split_ifs with hx
      · rw [mul_one, abs_of_nonneg hx]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hx)]
    rw [hf_sgn] at hlim_abs
    refine le_of_tendsto hlim_abs (Eventually.of_forall fun n ↦ ?_)
    have hle1 : (∫ x in B k, u (Φ n) x * sgn x ∂μ) ≤ ∫ x in B k, |u (Φ n) x| ∂μ := by
      refine integral_mono ?_ (hu_int (Φ n)).abs.integrableOn fun x ↦ ?_
      · refine (hu_int (Φ n)).abs.integrableOn.mono'
          ((hu_int (Φ n)).aestronglyMeasurable.restrict.mul hsgn_meas.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
        dsimp only [sgn]; rw [Real.norm_eq_abs, abs_mul]
        split_ifs <;> simp
      · dsimp only [sgn]; split_ifs
        · rw [mul_one]; exact le_abs_self _
        · rw [mul_neg_one]; exact neg_le_abs _
    exact hle1.trans ((setIntegral_le_integral (hu_int (Φ n)).abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans (hu_bdd (Φ n)))
  have hf_int : Integrable f μ := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hsup : (fun x ↦ ‖f x‖ₑ) =
        fun x ↦ ⨆ k : ℕ, (B k).indicator (fun y ↦ ‖f y‖ₑ) x := by
      ext x
      apply le_antisymm
      · obtain ⟨k, hk⟩ := mem_iUnion.mp (hB_univ.symm ▸ mem_univ x)
        exact le_iSup_of_le k (by rw [indicator_of_mem hk])
      · exact iSup_le fun k ↦ by by_cases hx : x ∈ B k <;> simp [hx]
    rw [hsup, lintegral_iSup]
    · refine lt_of_le_of_lt (b := ENNReal.ofReal (max C 0)) (iSup_le fun k ↦ ?_)
        ENNReal.ofReal_lt_top
      rw [lintegral_indicator (hB_meas k)]
      have hfk_int : IntegrableOn f (B k) μ := (hfk_lim k).2.1.congr (hf_eq_fk k).symm
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hfk_int]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (∫ x in B k, ‖f x‖ ∂μ) = ∫ x in B k, |f x| ∂μ := rfl
      rw [h1]
      exact (hf_Bk_le k).trans (le_max_left _ _)
    · exact fun k ↦ hf_meas.eNorm.indicator (hB_meas k)
    · intro a b hab x
      dsimp only
      by_cases hx : x ∈ B a
      · rw [indicator_of_mem hx, indicator_of_mem (hB_mono hab hx)]
      · rw [indicator_of_notMem hx]; exact zero_le
  -- Global weak convergence via tightness
  refine ⟨f, Φ, hf_meas, hΦ, fun n ↦ hu_int (Φ n), hf_int, fun g hgm ⟨M, hM⟩ ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨k₁, hk₁⟩ := hu_tight (ε / (4 * M')) (by positivity)
  -- Also find `k₂` so that `∫_{(B k₂)ᶜ} |f| ≤ ε / (4 * M')`
  have hf_tail : Tendsto (fun k ↦ ∫ x in (B k)ᶜ, |f x| ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ∫ x in B k, |f x| ∂μ) atTop (𝓝 (∫ x, |f x| ∂μ)) := by
      have h2 := tendsto_integral_of_dominated_convergence (fun x ↦ |f x|)
        (fun k ↦ hf_int.abs.aestronglyMeasurable.indicator (hB_meas k))
        hf_int.abs
        (fun k ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ B k <;> simp [hx, abs_nonneg])
        (Eventually.of_forall fun x ↦ by
          obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (hB_univ.symm ▸ mem_univ x)
          exact tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦
            indicator_of_mem (hB_mono hk hk₀) _)
      simpa only [integral_indicator (hB_meas _)] using h2
    have hsub : ∀ k, (∫ x in (B k)ᶜ, |f x| ∂μ) =
        (∫ x, |f x| ∂μ) - ∫ x in B k, |f x| ∂μ := by
      intro k; linarith [integral_add_compl (hB_meas k) hf_int.abs]
    simp_rw [hsub]
    simpa only [sub_self] using (tendsto_const_nhds (x := ∫ x, |f x| ∂μ)).sub h1
  obtain ⟨k₂, hk₂⟩ := (Metric.tendsto_atTop.mp hf_tail) (ε / (4 * M')) (by positivity)
  let k := max k₁ k₂
  have hu_tail_k : ∀ n, (∫ x in (B k)ᶜ, |u (Φ n) x| ∂μ) ≤ ε / (4 * M') := fun n ↦
    (setIntegral_mono_set (hu_int (Φ n)).abs.integrableOn
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall (compl_subset_compl.mpr (hB_mono (le_max_left _ _))))).trans
      (hk₁ (Φ n))
  have hf_tail_k : (∫ x in (B k)ᶜ, |f x| ∂μ) ≤ ε / (4 * M') := by
    have hle : (∫ x in (B k)ᶜ, |f x| ∂μ) ≤ ∫ x in (B k₂)ᶜ, |f x| ∂μ :=
      setIntegral_mono_set hf_int.abs.integrableOn
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (compl_subset_compl.mpr (hB_mono (le_max_right _ _))))
    have hk2' : (∫ x in (B k₂)ᶜ, |f x| ∂μ) < ε / (4 * M') := by
      have := hk₂ k₂ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at this
      exact this
    exact hle.trans hk2'.le
  have hlim_k := ((hfk_lim k).congr_limit (hf_eq_fk k).symm).2.2 g hgm.restrict
    ⟨M, ae_restrict_of_ae hM⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_k) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hg_int : ∀ z : α → ℝ, Integrable z μ →
      Integrable (fun x ↦ z x * g x) μ := fun z hz ↦ by
    refine (hz.abs.const_mul M').mono' (hz.aestronglyMeasurable.mul hgm) ?_
    filter_upwards [hM] with x hx
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left M 1)) (abs_nonneg _)
  have htail_g : ∀ z : α → ℝ, Integrable z μ →
      (∫ x in (B k)ᶜ, |z x| ∂μ) ≤ ε / (4 * M') →
      |∫ x in (B k)ᶜ, z x * g x ∂μ| ≤ ε / 4 := by
    intro z hz hzt
    calc |∫ x in (B k)ᶜ, z x * g x ∂μ|
        ≤ ∫ x in (B k)ᶜ, |z x * g x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x in (B k)ᶜ, M' * |z x| ∂μ := by
          refine integral_mono_ae (hg_int z hz).abs.integrableOn
            (hz.abs.const_mul M').integrableOn ?_
          filter_upwards [ae_restrict_of_ae hM] with x hx
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left M 1)) (abs_nonneg _)
      _ = M' * ∫ x in (B k)ᶜ, |z x| ∂μ := integral_const_mul _ _
      _ ≤ M' * (ε / (4 * M')) := mul_le_mul_of_nonneg_left hzt hM'_pos.le
      _ = ε / 4 := by field_simp
  have hsplit_u := (integral_add_compl (hB_meas k) (hg_int _ (hu_int (Φ n)))).symm
  have hsplit_f := (integral_add_compl (hB_meas k) (hg_int f hf_int)).symm
  dsimp only [Function.comp_apply]
  rw [Real.dist_eq, hsplit_u, hsplit_f]
  have h1 : |(∫ x in B k, u (Φ n) x * g x ∂μ) - ∫ x in B k, f x * g x ∂μ| < ε / 2 := by
    simpa [Real.dist_eq] using hN n hn
  have h2 := htail_g _ (hu_int (Φ n)) (hu_tail_k n)
  have h3 := htail_g f hf_int hf_tail_k
  have htri : |((∫ x in B k, u (Φ n) x * g x ∂μ) + ∫ x in (B k)ᶜ, u (Φ n) x * g x ∂μ) -
      ((∫ x in B k, f x * g x ∂μ) + ∫ x in (B k)ᶜ, f x * g x ∂μ)| ≤
      |(∫ x in B k, u (Φ n) x * g x ∂μ) - ∫ x in B k, f x * g x ∂μ| +
        |∫ x in (B k)ᶜ, u (Φ n) x * g x ∂μ| + |∫ x in (B k)ᶜ, f x * g x ∂μ| := by
    let a₁ := ∫ x in B k, u (Φ n) x * g x ∂μ
    let a₂ := ∫ x in (B k)ᶜ, u (Φ n) x * g x ∂μ
    let b₁ := ∫ x in B k, f x * g x ∂μ
    let b₂ := ∫ x in (B k)ᶜ, f x * g x ∂μ
    change |(a₁ + a₂) - (b₁ + b₂)| ≤ |a₁ - b₁| + |a₂| + |b₂|
    rw [show (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) by ring]
    linarith [abs_add_le (a₁ - b₁) (a₂ - b₂), abs_sub a₂ b₂]
  linarith

end WeakL1

/-! ### Non-Vacuity Witnesses -/

section WeakL1Witnesses

/-- Positive non-vacuity witness for `TendstoWeakL1` on `(ℝ, volume)` using the indicator of
`[0, 1]`. -/
theorem exists_tendstoWeakL1 :
    ∃ (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∫ x, f x ∂(volume : Measure ℝ)) ≠ 0 ∧ TendstoWeakL1 (volume : Measure ℝ) u f := by
  let f : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  have hf_int : Integrable f (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hf_val : (∫ x, f x ∂(volume : Measure ℝ)) = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  refine ⟨fun _ ↦ f, f, by rw [hf_val]; exact one_ne_zero, ?_⟩
  exact tendstoWeakL1_of_strong_L1 (fun _ ↦ hf_int) hf_int (by simp)

/-- Negative non-vacuity witness for `TendstoWeakL1` on `(ℝ, volume)`: a constant sequence of
integrable indicator functions does not converge weakly in $L^1$ to `0`. -/
theorem exists_not_tendstoWeakL1 :
    ∃ (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ n, Integrable (u n) (volume : Measure ℝ)) ∧
      Integrable f (volume : Measure ℝ) ∧
      ¬ TendstoWeakL1 (volume : Measure ℝ) u f := by
  let g : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  have hg_int : Integrable g (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hg_val : (∫ x, g x ∂(volume : Measure ℝ)) = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  refine ⟨fun _ ↦ g, 0, fun _ ↦ hg_int, integrable_zero _ _ _, fun hw ↦ ?_⟩
  have hlim := hw.tendsto_integral
  simp only [hg_val, Pi.zero_apply, integral_zero] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Positive non-vacuity witness for `UnifEquiIntegrable` on `(ℝ, volume)` using the indicator of
`[0, 1]`. -/
theorem exists_unifEquiIntegrable :
    ∃ u : ℕ → ℝ → ℝ,
      (∀ n, (∫ x, u n x ∂(volume : Measure ℝ)) ≠ 0) ∧
      UnifEquiIntegrable (volume : Measure ℝ) u := by
  let g : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  have hg_int : Integrable g (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hg_val : (∫ x, g x ∂(volume : Measure ℝ)) = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  have hlog0 : (fun x : ℝ ↦ |g x| * |Real.log (|g x|)|) = fun _ ↦ 0 := by
    ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [g, hx]
  refine ⟨fun _ ↦ g, fun _ ↦ by rw [hg_val]; exact one_ne_zero, ?_⟩
  exact unifEquiIntegrable_of_llogl_bound (C := 0) (fun _ ↦ hg_int)
    (fun _ ↦ by rw [hlog0]; exact integrable_zero _ _ _)
    (fun _ ↦ by rw [hlog0, integral_zero])

/-- Negative non-vacuity witness for `UnifEquiIntegrable` on `(ℝ, volume)`: concentrating spikes
`(n + 1) · 1_{[0, (n + 1)⁻¹]}` have unit $L^1$ norm for all `n` yet are not uniformly
equi-integrable. -/
theorem exists_not_unifEquiIntegrable :
    ∃ u : ℕ → ℝ → ℝ,
      (∀ n, Integrable (u n) (volume : Measure ℝ)) ∧
      (∀ n, (∫ x, |u n x| ∂(volume : Measure ℝ)) = 1) ∧
      ¬ UnifEquiIntegrable (volume : Measure ℝ) u := by
  let s : ℕ → Set ℝ := fun n ↦ Set.Icc (0 : ℝ) (((n : ℝ) + 1)⁻¹)
  let u : ℕ → ℝ → ℝ := fun n ↦ Set.indicator (s n) (fun _ ↦ (n : ℝ) + 1)
  have hu_abs : ∀ n x, |u n x| = u n x := fun n x ↦ by
    by_cases hx : x ∈ s n
    · have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      simp only [u, Set.indicator_of_mem hx, abs_of_nonneg hnn]
    · simp [u, hx]
  have hu_int : ∀ n, Integrable (u n) (volume : Measure ℝ) := fun n ↦
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hu_set : ∀ n, (∫ x in s n, |u n x| ∂(volume : Measure ℝ)) = 1 := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcongr : (∫ x in s n, |u n x| ∂(volume : Measure ℝ)) =
        ∫ _ in s n, ((n : ℝ) + 1) ∂(volume : Measure ℝ) :=
      setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
        rw [hu_abs]; simp only [u, Set.indicator_of_mem hx]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hu_norm : ∀ n, (∫ x, |u n x| ∂(volume : Measure ℝ)) = 1 := fun n ↦ by
    calc (∫ x, |u n x| ∂(volume : Measure ℝ))
        = ∫ x, u n x ∂(volume : Measure ℝ) :=
          integral_congr_ae (Eventually.of_forall (hu_abs n))
      _ = ∫ _ in s n, ((n : ℝ) + 1) ∂(volume : Measure ℝ) :=
          integral_indicator measurableSet_Icc
      _ = ∫ x in s n, |u n x| ∂(volume : Measure ℝ) :=
          (setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
            rw [hu_abs]; exact Set.indicator_of_mem hx _).symm
      _ = 1 := hu_set n
  refine ⟨u, hu_int, hu_norm, fun hequi ↦ ?_⟩
  obtain ⟨δ, hδ, hδu⟩ := hequi (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_ge (δ⁻¹)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ δ := by
    rw [inv_le_comm₀ hpos hδ]
    exact hn.trans (by linarith)
  have hvol : volume (s n) ≤ ENNReal.ofReal δ := by
    rw [Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_le_ofReal hinv_le
  have hle := hδu n (s n) measurableSet_Icc hvol
  rw [hu_set n] at hle
  linarith

end WeakL1Witnesses

end MeasureTheory
