module

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Asynchronous Stochastic Contraction Convergence

This module formalizes the Bertsekas–Tsitsiklis / Singh–Jaakkola–Littman–Szepesvári
asynchronous stochastic contraction convergence theorem on finite state spaces `S` equipped with
Mathlib's native `Pi` supremum norm `‖·‖` on `S → ℝ`, together with non-vacuity and sharpness
witnesses on `Bool`:

1. **Asynchronous stochastic contraction schemes**
   (`ProbabilityTheory.IsAsyncContraction`, `ProbabilityTheory.isAsyncContraction_iff`):
   adapted coordinatewise Robbins–Monro step sizes `α_t(ω, s) ∈ [0, 1]`, recursion
   `Δ_{t+1}(ω, s) = (1 - α_t(ω, s)) Δ_t(ω, s) + α_t(ω, s) F_t(ω, s)`, `β`-contractive
   conditional expectation `|𝔼[F_t(s) | ℱ_t]| ≤ β ‖Δ_t‖ + c_t` with `β ∈ [0, 1)` and `c_t → 0`
   a.s., and quadratic conditional variance `Var(F_t(s) | ℱ_t) ≤ K (1 + ‖Δ_t‖)^2` a.s.
2. **Almost-sure convergence of asynchronous contractions**
   (`ProbabilityTheory.tendsto_zero_ae_of_async_contraction`,
   `ProbabilityTheory.tendsto_norm_zero_ae_of_async_contraction`,
   `ProbabilityTheory.IsAsyncContraction.ae_tendsto_zero`,
   `ProbabilityTheory.IsAsyncContraction.ae_tendsto_norm_zero`):
   via clamped step sizes, running supremum-norm envelope normalization
   `B_t = 1 + max_{k ≤ t} ‖Δ_k‖`, Robbins–Siegmund almost-supermartingale convergence
   (`MeasureTheory.IsAlmostSupermartingale`) for normalized noise iterates `W_t → 0` a.s.,
   samplewise Abel summation to deduce boundedness `sup_t B_t < ∞` a.s., and iterated
   application of `ProbabilityTheory.tendsto_zero_of_contraction_perturbation` to conclude `Δ_t → 0`
   and `‖Δ_t‖ → 0` almost surely.
3. **Non-vacuity and sharpness witnesses on `Bool`**
   (`ProbabilityTheory.exists_nontrivial_async_contraction_tendsto_zero`,
   `ProbabilityTheory.exists_async_contraction_fail_of_beta_one`):
   an asynchronous multi-coordinate contraction with `β = 1 / 2` and non-zero martingale noise on
   the fair-coin space converging to `0` everywhere, and a `β = 1` counterexample satisfying all
   other hypotheses where iterates remain bounded away from `0`.

## Main declarations

* `ProbabilityTheory.IsAsyncContraction`, `ProbabilityTheory.isAsyncContraction_iff`:
  asynchronous stochastic contraction scheme predicate and characterization.
* `ProbabilityTheory.tendsto_zero_ae_of_async_contraction`,
  `ProbabilityTheory.tendsto_norm_zero_ae_of_async_contraction`: almost-sure vector and sup-norm
  convergence of asynchronous stochastic contractions.
* `ProbabilityTheory.IsAsyncContraction.ae_tendsto_zero`,
  `ProbabilityTheory.IsAsyncContraction.ae_tendsto_norm_zero`: dot-notation forms for
  `ProbabilityTheory.IsAsyncContraction`.
* `ProbabilityTheory.exists_nontrivial_async_contraction_tendsto_zero`,
  `ProbabilityTheory.exists_async_contraction_fail_of_beta_one`: positive non-triviality witness
  (`β = 1 / 2`, non-zero noise) and negative `β = 1` sharpness witness on `Bool`.
-/

public section

open MeasureTheory Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Asynchronous stochastic contraction predicate -/

section AsyncContractionDef

/-- Predicate bundling the Bertsekas–Tsitsiklis / Singh–Jaakkola–Littman–Szepesvári asynchronous
stochastic contraction assumptions for step sizes `α`, iterates `Δ`, operator samples `F`,
vanishing slack `c`, contraction factor `β ∈ [0, 1)`, and variance growth constant `K ≥ 0` on a
filtered measure space `(ℱ, P)`. -/
@[expose] def IsAsyncContraction {Ω S : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    (α Δ F : ℕ → Ω → S → ℝ) (c : ℕ → Ω → ℝ) (β K : ℝ)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : Prop :=
  (∀ t, Measurable[ℱ t] (α t)) ∧
  (∀ t, Measurable[ℱ t] (Δ t)) ∧
  (∀ t, Measurable[ℱ (t + 1)] (F t)) ∧
  (∀ t s, MemLp (fun ω ↦ F t ω s) 2 P) ∧
  (∀ t, ∀ᵐ ω ∂P, ∀ s, Δ (t + 1) ω s = (1 - α t ω s) * Δ t ω s + α t ω s * F t ω s) ∧
  (∀ t, ∀ᵐ ω ∂P, ∀ s, 0 ≤ α t ω s) ∧
  (∀ t, ∀ᵐ ω ∂P, ∀ s, α t ω s ≤ 1) ∧
  (∀ᵐ ω ∂P, ∀ s, ¬ Summable (fun t ↦ α t ω s)) ∧
  (∀ᵐ ω ∂P, ∀ s, Summable (fun t ↦ α t ω s ^ 2)) ∧
  0 ≤ β ∧ β < 1 ∧
  (∀ t, ∀ᵐ ω ∂P, ∀ s, |P[fun ω' ↦ F t ω' s | ℱ t] ω| ≤ β * ‖Δ t ω‖ + c t ω) ∧
  (∀ᵐ ω ∂P, Tendsto (fun t ↦ c t ω) atTop (𝓝 0)) ∧
  0 ≤ K ∧
  (∀ t, ∀ᵐ ω ∂P, ∀ s,
    P[fun ω' ↦ (F t ω' s - P[fun ω'' ↦ F t ω'' s | ℱ t] ω') ^ 2 | ℱ t] ω ≤
      K * (1 + ‖Δ t ω‖) ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.IsAsyncContraction`. -/
theorem isAsyncContraction_def {Ω S : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    (α Δ F : ℕ → Ω → S → ℝ) (c : ℕ → Ω → ℝ) (β K : ℝ)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    IsAsyncContraction α Δ F c β K ℱ P =
      ((∀ t, Measurable[ℱ t] (α t)) ∧
      (∀ t, Measurable[ℱ t] (Δ t)) ∧
      (∀ t, Measurable[ℱ (t + 1)] (F t)) ∧
      (∀ t s, MemLp (fun ω ↦ F t ω s) 2 P) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, Δ (t + 1) ω s = (1 - α t ω s) * Δ t ω s + α t ω s * F t ω s) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, 0 ≤ α t ω s) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, α t ω s ≤ 1) ∧
      (∀ᵐ ω ∂P, ∀ s, ¬ Summable (fun t ↦ α t ω s)) ∧
      (∀ᵐ ω ∂P, ∀ s, Summable (fun t ↦ α t ω s ^ 2)) ∧
      0 ≤ β ∧ β < 1 ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, |P[fun ω' ↦ F t ω' s | ℱ t] ω| ≤ β * ‖Δ t ω‖ + c t ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ c t ω) atTop (𝓝 0)) ∧
      0 ≤ K ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s,
        P[fun ω' ↦ (F t ω' s - P[fun ω'' ↦ F t ω'' s | ℱ t] ω') ^ 2 | ℱ t] ω ≤
          K * (1 + ‖Δ t ω‖) ^ 2)) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsAsyncContraction` by unfolding its adaptedness,
$L^2$, recursion, Robbins–Monro step-size, contraction, and conditional variance conditions. -/
@[grind =]
theorem isAsyncContraction_iff {Ω S : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    {α Δ F : ℕ → Ω → S → ℝ} {c : ℕ → Ω → ℝ} {β K : ℝ}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} :
    IsAsyncContraction α Δ F c β K ℱ P ↔
      (∀ t, Measurable[ℱ t] (α t)) ∧
      (∀ t, Measurable[ℱ t] (Δ t)) ∧
      (∀ t, Measurable[ℱ (t + 1)] (F t)) ∧
      (∀ t s, MemLp (fun ω ↦ F t ω s) 2 P) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, Δ (t + 1) ω s = (1 - α t ω s) * Δ t ω s + α t ω s * F t ω s) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, 0 ≤ α t ω s) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, α t ω s ≤ 1) ∧
      (∀ᵐ ω ∂P, ∀ s, ¬ Summable (fun t ↦ α t ω s)) ∧
      (∀ᵐ ω ∂P, ∀ s, Summable (fun t ↦ α t ω s ^ 2)) ∧
      0 ≤ β ∧ β < 1 ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, |P[fun ω' ↦ F t ω' s | ℱ t] ω| ≤ β * ‖Δ t ω‖ + c t ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ c t ω) atTop (𝓝 0)) ∧
      0 ≤ K ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s,
        P[fun ω' ↦ (F t ω' s - P[fun ω'' ↦ F t ω'' s | ℱ t] ω') ^ 2 | ℱ t] ω ≤
          K * (1 + ‖Δ t ω‖) ^ 2) := by
  rfl

end AsyncContractionDef

/-! ### Clamped step sizes, running norm envelope, and normalized noise process -/

section StochasticHelpers

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω}

private def asyncClampStep (α : ℕ → Ω → S → ℝ) (t : ℕ) (ω : Ω) (s : S) : ℝ :=
  max 0 (min 1 (α t ω s))

private lemma asyncClampStep_nonneg (α : ℕ → Ω → S → ℝ) (t : ℕ) (ω : Ω) (s : S) :
    0 ≤ asyncClampStep α t ω s :=
  le_max_left _ _

private lemma asyncClampStep_le_one (α : ℕ → Ω → S → ℝ) (t : ℕ) (ω : Ω) (s : S) :
    asyncClampStep α t ω s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma asyncClampStep_eq_of_mem (α : ℕ → Ω → S → ℝ) {t : ℕ} {ω : Ω} {s : S}
    (h0 : 0 ≤ α t ω s) (h1 : α t ω s ≤ 1) :
    asyncClampStep α t ω s = α t ω s := by
  rw [asyncClampStep, min_eq_right h1, max_eq_right h0]

private lemma stronglyMeasurable_asyncClampStep {ℱ : Filtration ℕ mΩ}
    {α : ℕ → Ω → S → ℝ} (hℱ_α : ∀ t, Measurable[ℱ t] (α t)) (t : ℕ) (s : S) :
    StronglyMeasurable[ℱ t] (fun ω ↦ asyncClampStep α t ω s) := by
  have hαs : Measurable[ℱ t] (fun ω ↦ α t ω s) := (measurable_pi_apply s).comp (hℱ_α t)
  exact (measurable_const.max (measurable_const.min hαs)).stronglyMeasurable

private noncomputable def asyncNoise (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (F : ℕ → Ω → S → ℝ) (t : ℕ) (ω : Ω) (s : S) : ℝ :=
  F t ω s - P[fun ω' ↦ F t ω' s | ℱ t] ω

private lemma stronglyMeasurable_asyncNoise {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {F : ℕ → Ω → S → ℝ} (hℱ_F : ∀ t, Measurable[ℱ (t + 1)] (F t)) (t : ℕ) (s : S) :
    StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ asyncNoise P ℱ F t ω s) := by
  have hF_sm : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ F t ω s) :=
    ((measurable_pi_apply s).comp (hℱ_F t)).stronglyMeasurable
  have hcond_sm : StronglyMeasurable[ℱ (t + 1)] (P[fun ω' ↦ F t ω' s | ℱ t]) :=
    stronglyMeasurable_condExp.mono (ℱ.mono t.le_succ)
  exact hF_sm.sub hcond_sm

private lemma memLp_two_asyncNoise {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {F : ℕ → Ω → S → ℝ} (hF_L2 : ∀ t s, MemLp (fun ω ↦ F t ω s) 2 P) (t : ℕ) (s : S) :
    MemLp (fun ω ↦ asyncNoise P ℱ F t ω s) 2 P :=
  (hF_L2 t s).sub ((hF_L2 t s).condExp one_le_two)

private lemma condExp_asyncNoise_ae_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {F : ℕ → Ω → S → ℝ}
    (hF_L2 : ∀ t s, MemLp (fun ω ↦ F t ω s) 2 P) (t : ℕ) (s : S) :
    P[fun ω' ↦ asyncNoise P ℱ F t ω' s | ℱ t] =ᵐ[P] 0 := by
  have hF_int : Integrable (fun ω' ↦ F t ω' s) P := (hF_L2 t s).integrable one_le_two
  have hsub : (fun ω' ↦ asyncNoise P ℱ F t ω' s) =
      (fun ω' ↦ F t ω' s) - P[fun ω' ↦ F t ω' s | ℱ t] :=
    rfl
  rw [hsub]
  refine (condExp_sub hF_int integrable_condExp (ℱ t)).trans ?_
  rw [condExp_of_stronglyMeasurable (ℱ.le t) stronglyMeasurable_condExp integrable_condExp,
    sub_self]

private noncomputable def asyncRunningBound [Fintype S] (Δ : ℕ → Ω → S → ℝ) (t : ℕ)
    (ω : Ω) : ℝ :=
  1 + Finset.sup' (Finset.range (t + 1)) ⟨0, Finset.mem_range.2 t.succ_pos⟩
    (fun k ↦ ‖Δ k ω‖)

private lemma one_le_asyncRunningBound [Fintype S] (Δ : ℕ → Ω → S → ℝ) (t : ℕ) (ω : Ω) :
    1 ≤ asyncRunningBound Δ t ω := by
  have h0 : 0 ≤ Finset.sup' (Finset.range (t + 1)) ⟨0, Finset.mem_range.2 t.succ_pos⟩
      (fun k ↦ ‖Δ k ω‖) :=
    (norm_nonneg (Δ 0 ω)).trans (Finset.le_sup' (fun k ↦ ‖Δ k ω‖)
      (Finset.mem_range.2 t.succ_pos))
  linarith [show asyncRunningBound Δ t ω = 1 + Finset.sup' (Finset.range (t + 1))
    ⟨0, Finset.mem_range.2 t.succ_pos⟩ (fun k ↦ ‖Δ k ω‖) from rfl]

private lemma asyncRunningBound_mono [Fintype S] (Δ : ℕ → Ω → S → ℝ) (ω : Ω) :
    Monotone (fun t ↦ asyncRunningBound Δ t ω) := by
  intro m n hmn
  dsimp only [asyncRunningBound]
  gcongr
  exact Finset.sup'_mono (fun k ↦ ‖Δ k ω‖) (Finset.range_mono (Nat.succ_le_succ hmn))
    ⟨0, Finset.mem_range.2 m.succ_pos⟩

private lemma one_add_norm_le_asyncRunningBound [Fintype S] (Δ : ℕ → Ω → S → ℝ) {k t : ℕ}
    (hkt : k ≤ t) (ω : Ω) :
    1 + ‖Δ k ω‖ ≤ asyncRunningBound Δ t ω := by
  have hk : k ∈ Finset.range (t + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hkt)
  have hsup : ‖Δ k ω‖ ≤ Finset.sup' (Finset.range (t + 1))
      ⟨0, Finset.mem_range.2 t.succ_pos⟩ (fun j ↦ ‖Δ j ω‖) :=
    Finset.le_sup' (fun j ↦ ‖Δ j ω‖) hk
  dsimp only [asyncRunningBound]
  linarith

private lemma stronglyMeasurable_asyncRunningBound [Fintype S] {ℱ : Filtration ℕ mΩ}
    {Δ : ℕ → Ω → S → ℝ} (hℱ_Δ : ∀ t, Measurable[ℱ t] (Δ t)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (asyncRunningBound Δ t) := by
  have hsup : ∀ n : ℕ, StronglyMeasurable[ℱ n] (fun ω ↦ Finset.sup' (Finset.range (n + 1))
      ⟨0, Finset.mem_range.2 n.succ_pos⟩ (fun k ↦ ‖Δ k ω‖)) := by
    intro n
    induction n with
    | zero =>
      have heq : (fun ω ↦ Finset.sup' (Finset.range 1) ⟨0, Finset.mem_range.2 Nat.zero_lt_one⟩
          (fun k ↦ ‖Δ k ω‖)) = fun ω ↦ ‖Δ 0 ω‖ := by
        ext ω
        simp
      rw [heq]
      exact (hℱ_Δ 0).stronglyMeasurable.norm
    | succ j ih =>
      have heq : (fun ω ↦ Finset.sup' (Finset.range (j + 2))
          ⟨0, Finset.mem_range.2 (j + 1).succ_pos⟩ (fun k ↦ ‖Δ k ω‖)) =
          fun ω ↦ max (Finset.sup' (Finset.range (j + 1))
            ⟨0, Finset.mem_range.2 j.succ_pos⟩ (fun k ↦ ‖Δ k ω‖)) ‖Δ (j + 1) ω‖ := by
        ext ω
        refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) (max_le ?_ ?_)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with hlt | rfl
          · exact le_max_of_le_left (Finset.le_sup' (fun k ↦ ‖Δ k ω‖) (Finset.mem_range.mpr hlt))
          · exact le_max_right _ _
        · exact Finset.sup'_le _ _ fun k hk ↦ Finset.le_sup' (fun k ↦ ‖Δ k ω‖)
            (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
        · exact Finset.le_sup' (fun k ↦ ‖Δ k ω‖) (Finset.mem_range.mpr (Nat.lt_succ_self _))
      rw [heq]
      exact @StronglyMeasurable.fun_sup Ω ℝ _ _ (ℱ (j + 1)) _ _ _
        (ih.mono (ℱ.mono j.le_succ)) (hℱ_Δ (j + 1)).stronglyMeasurable.norm
  exact stronglyMeasurable_const.add (hsup t)

private noncomputable def asyncNormNoise [Fintype S] (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (Δ F : ℕ → Ω → S → ℝ) (t : ℕ) (ω : Ω) (s : S) : ℝ :=
  asyncNoise P ℱ F t ω s / asyncRunningBound Δ t ω

private lemma stronglyMeasurable_asyncNormNoise [Fintype S] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {Δ F : ℕ → Ω → S → ℝ} (hℱ_Δ : ∀ t, Measurable[ℱ t] (Δ t))
    (hℱ_F : ∀ t, Measurable[ℱ (t + 1)] (F t)) (t : ℕ) (s : S) :
    StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ asyncNormNoise P ℱ Δ F t ω s) := by
  have heq : (fun ω ↦ asyncNormNoise P ℱ Δ F t ω s) =
      fun ω ↦ asyncNoise P ℱ F t ω s * (asyncRunningBound Δ t ω)⁻¹ := by
    ext ω
    rw [asyncNormNoise, div_eq_mul_inv]
  rw [heq]
  exact (stronglyMeasurable_asyncNoise hℱ_F t s).mul
    ((stronglyMeasurable_asyncRunningBound hℱ_Δ t).mono (ℱ.mono t.le_succ)).inv₀

private lemma memLp_two_asyncNormNoise [Fintype S] {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {Δ F : ℕ → Ω → S → ℝ}
    (hℱ_Δ : ∀ t, Measurable[ℱ t] (Δ t)) (hℱ_F : ∀ t, Measurable[ℱ (t + 1)] (F t))
    (hF_L2 : ∀ t s, MemLp (fun ω ↦ F t ω s) 2 P) (t : ℕ) (s : S) :
    MemLp (fun ω ↦ asyncNormNoise P ℱ Δ F t ω s) 2 P := by
  refine (memLp_two_asyncNoise (ℱ := ℱ) hF_L2 t s).mono
    ((stronglyMeasurable_asyncNormNoise hℱ_Δ hℱ_F t s).mono (ℱ.le (t + 1))).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [asyncNormNoise, Real.norm_eq_abs, abs_div, Real.norm_eq_abs]
  have hB : 1 ≤ |asyncRunningBound Δ t ω| := by
    have h1 := one_le_asyncRunningBound Δ t ω
    rwa [abs_of_nonneg (by linarith)]
  exact div_le_self (abs_nonneg _) hB

private lemma condExp_asyncNormNoise_ae_eq_zero [Fintype S] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Δ F : ℕ → Ω → S → ℝ}
    (hℱ_Δ : ∀ t, Measurable[ℱ t] (Δ t)) (hℱ_F : ∀ t, Measurable[ℱ (t + 1)] (F t))
    (hF_L2 : ∀ t s, MemLp (fun ω ↦ F t ω s) 2 P) (t : ℕ) (s : S) :
    P[fun ω' ↦ asyncNormNoise P ℱ Δ F t ω' s | ℱ t] =ᵐ[P] 0 := by
  have hBinv_sm : StronglyMeasurable[ℱ t] (fun ω ↦ (asyncRunningBound Δ t ω)⁻¹) :=
    (stronglyMeasurable_asyncRunningBound hℱ_Δ t).inv₀
  have hprod_eq : (fun ω ↦ asyncNormNoise P ℱ Δ F t ω s) =
      (fun ω ↦ (asyncRunningBound Δ t ω)⁻¹) * (fun ω ↦ asyncNoise P ℱ F t ω s) := by
    ext ω
    rw [Pi.mul_apply, asyncNormNoise, div_eq_inv_mul]
  have hw_int : Integrable (fun ω ↦ asyncNoise P ℱ F t ω s) P :=
    (memLp_two_asyncNoise hF_L2 t s).integrable one_le_two
  have hwhat_int : Integrable (fun ω ↦ asyncNormNoise P ℱ Δ F t ω s) P :=
    (memLp_two_asyncNormNoise hℱ_Δ hℱ_F hF_L2 t s).integrable one_le_two
  rw [hprod_eq]
  refine (condExp_mul_of_stronglyMeasurable_left hBinv_sm (hprod_eq ▸ hwhat_int) hw_int).trans ?_
  filter_upwards [condExp_asyncNoise_ae_eq_zero hF_L2 t s] with ω hω
  simp only [Pi.mul_apply, Pi.zero_apply] at hω ⊢
  rw [hω, mul_zero]

private lemma condExp_asyncNormNoise_sq_ae_le [Fintype S] {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {Δ F : ℕ → Ω → S → ℝ} {K : ℝ}
    (hℱ_Δ : ∀ t, Measurable[ℱ t] (Δ t)) (hℱ_F : ∀ t, Measurable[ℱ (t + 1)] (F t))
    (hF_L2 : ∀ t s, MemLp (fun ω ↦ F t ω s) 2 P) (hK_nn : 0 ≤ K)
    (hcond_var : ∀ t, ∀ᵐ ω ∂P, ∀ s,
      P[fun ω' ↦ (F t ω' s - P[fun ω'' ↦ F t ω'' s | ℱ t] ω') ^ 2 | ℱ t] ω ≤
        K * (1 + ‖Δ t ω‖) ^ 2)
    (t : ℕ) (s : S) :
    P[fun ω' ↦ asyncNormNoise P ℱ Δ F t ω' s ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ K := by
  have hBinv2_sm : StronglyMeasurable[ℱ t] (fun ω ↦ (asyncRunningBound Δ t ω)⁻¹ ^ 2) :=
    (stronglyMeasurable_asyncRunningBound hℱ_Δ t).inv₀.pow 2
  have hprod_eq : (fun ω ↦ asyncNormNoise P ℱ Δ F t ω s ^ 2) =
      (fun ω ↦ (asyncRunningBound Δ t ω)⁻¹ ^ 2) * (fun ω ↦ asyncNoise P ℱ F t ω s ^ 2) := by
    ext ω
    rw [Pi.mul_apply, asyncNormNoise, div_eq_inv_mul, mul_pow]
  have hw2_int : Integrable (fun ω ↦ asyncNoise P ℱ F t ω s ^ 2) P :=
    (memLp_two_asyncNoise (ℱ := ℱ) hF_L2 t s).integrable_sq
  have hwhat2_int : Integrable (fun ω ↦ asyncNormNoise P ℱ Δ F t ω s ^ 2) P :=
    (memLp_two_asyncNormNoise hℱ_Δ hℱ_F hF_L2 t s).integrable_sq
  have hpull := condExp_mul_of_stronglyMeasurable_left hBinv2_sm (hprod_eq ▸ hwhat2_int) hw2_int
  rw [← hprod_eq] at hpull
  filter_upwards [hpull, hcond_var t] with ω hω hvar
  rw [hω, Pi.mul_apply]
  have hB1 : 1 ≤ asyncRunningBound Δ t ω := one_le_asyncRunningBound Δ t ω
  have hB_pos : 0 < asyncRunningBound Δ t ω := by linarith
  have hnorm_le : 1 + ‖Δ t ω‖ ≤ asyncRunningBound Δ t ω :=
    one_add_norm_le_asyncRunningBound Δ le_rfl ω
  have hsq_le : (1 + ‖Δ t ω‖) ^ 2 ≤ asyncRunningBound Δ t ω ^ 2 :=
    pow_le_pow_left₀ (by positivity) hnorm_le 2
  have hvar' : P[fun ω' ↦ asyncNoise P ℱ F t ω' s ^ 2 | ℱ t] ω ≤ K * (1 + ‖Δ t ω‖) ^ 2 :=
    hvar s
  calc (asyncRunningBound Δ t ω)⁻¹ ^ 2 * P[fun ω' ↦ asyncNoise P ℱ F t ω' s ^ 2 | ℱ t] ω
      ≤ (asyncRunningBound Δ t ω)⁻¹ ^ 2 * (K * (1 + ‖Δ t ω‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hvar' (sq_nonneg _)
    _ ≤ (asyncRunningBound Δ t ω)⁻¹ ^ 2 * (K * asyncRunningBound Δ t ω ^ 2) := by
        gcongr
    _ = K := by
        field_simp [hB_pos.ne']

private noncomputable def asyncNormIter [Fintype S] (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (α Δ F : ℕ → Ω → S → ℝ) : ℕ → Ω → S → ℝ
  | 0, _, _ => 0
  | t + 1, ω, s =>
    (1 - asyncClampStep α t ω s) * asyncNormIter P ℱ α Δ F t ω s +
      asyncClampStep α t ω s * asyncNormNoise P ℱ Δ F t ω s

private lemma asyncNormIter_succ [Fintype S] (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (α Δ F : ℕ → Ω → S → ℝ) (t : ℕ) (ω : Ω) (s : S) :
    asyncNormIter P ℱ α Δ F (t + 1) ω s =
      (1 - asyncClampStep α t ω s) * asyncNormIter P ℱ α Δ F t ω s +
        asyncClampStep α t ω s * asyncNormNoise P ℱ Δ F t ω s := by rfl

private lemma stronglyMeasurable_asyncNormIter [Fintype S] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {α Δ F : ℕ → Ω → S → ℝ} (hℱ_α : ∀ t, Measurable[ℱ t] (α t))
    (hℱ_Δ : ∀ t, Measurable[ℱ t] (Δ t)) (hℱ_F : ∀ t, Measurable[ℱ (t + 1)] (F t))
    (t : ℕ) (s : S) :
    StronglyMeasurable[ℱ t] (fun ω ↦ asyncNormIter P ℱ α Δ F t ω s) := by
  induction t with
  | zero => exact stronglyMeasurable_zero
  | succ k ih =>
    have h1a : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ 1 - asyncClampStep α k ω s) :=
      (stronglyMeasurable_const.sub (stronglyMeasurable_asyncClampStep hℱ_α k s)).mono
        (ℱ.mono k.le_succ)
    have ha : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ asyncClampStep α k ω s) :=
      (stronglyMeasurable_asyncClampStep hℱ_α k s).mono (ℱ.mono k.le_succ)
    have hW : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ asyncNormIter P ℱ α Δ F k ω s) :=
      ih.mono (ℱ.mono k.le_succ)
    have hwhat : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ asyncNormNoise P ℱ Δ F k ω s) :=
      stronglyMeasurable_asyncNormNoise hℱ_Δ hℱ_F k s
    exact (h1a.mul hW).add (ha.mul hwhat)

private lemma memLp_two_asyncNormIter [Fintype S] {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {α Δ F : ℕ → Ω → S → ℝ}
    (hℱ_α : ∀ t, Measurable[ℱ t] (α t)) (hℱ_Δ : ∀ t, Measurable[ℱ t] (Δ t))
    (hℱ_F : ∀ t, Measurable[ℱ (t + 1)] (F t)) (hF_L2 : ∀ t s, MemLp (fun ω ↦ F t ω s) 2 P)
    (t : ℕ) (s : S) :
    MemLp (fun ω ↦ asyncNormIter P ℱ α Δ F t ω s) 2 P := by
  induction t with
  | zero => exact MemLp.zero
  | succ k ih =>
    have h1a_sm : StronglyMeasurable (fun ω ↦ 1 - asyncClampStep α k ω s) :=
      (stronglyMeasurable_const.sub (stronglyMeasurable_asyncClampStep hℱ_α k s)).mono (ℱ.le k)
    have ha_sm : StronglyMeasurable (fun ω ↦ asyncClampStep α k ω s) :=
      (stronglyMeasurable_asyncClampStep hℱ_α k s).mono (ℱ.le k)
    have hW_sm : StronglyMeasurable (fun ω ↦ asyncNormIter P ℱ α Δ F k ω s) :=
      (stronglyMeasurable_asyncNormIter hℱ_α hℱ_Δ hℱ_F k s).mono (ℱ.le k)
    have hwhat_sm : StronglyMeasurable (fun ω ↦ asyncNormNoise P ℱ Δ F k ω s) :=
      (stronglyMeasurable_asyncNormNoise hℱ_Δ hℱ_F k s).mono (ℱ.le (k + 1))
    have ht1 : MemLp (fun ω ↦ (1 - asyncClampStep α k ω s) *
        asyncNormIter P ℱ α Δ F k ω s) 2 P := by
      refine ih.mono (h1a_sm.mul hW_sm).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      have h0 : 0 ≤ asyncClampStep α k ω s := asyncClampStep_nonneg α k ω s
      have h1 : asyncClampStep α k ω s ≤ 1 := asyncClampStep_le_one α k ω s
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have ht2 : MemLp (fun ω ↦ asyncClampStep α k ω s *
        asyncNormNoise P ℱ Δ F k ω s) 2 P := by
      refine (memLp_two_asyncNormNoise hℱ_Δ hℱ_F hF_L2 k s).mono
        (ha_sm.mul hwhat_sm).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      have h0 : 0 ≤ asyncClampStep α k ω s := asyncClampStep_nonneg α k ω s
      have h1 : asyncClampStep α k ω s ≤ 1 := asyncClampStep_le_one α k ω s
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (abs_nonneg _) h1
    exact ht1.add ht2

private lemma condExp_asyncNormIter_succ_sq_ae_le [Fintype S] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {α Δ F : ℕ → Ω → S → ℝ} {K : ℝ}
    (hℱ_α : ∀ t, Measurable[ℱ t] (α t)) (hℱ_Δ : ∀ t, Measurable[ℱ t] (Δ t))
    (hℱ_F : ∀ t, Measurable[ℱ (t + 1)] (F t)) (hF_L2 : ∀ t s, MemLp (fun ω ↦ F t ω s) 2 P)
    (hK_nn : 0 ≤ K)
    (hcond_var : ∀ t, ∀ᵐ ω ∂P, ∀ s,
      P[fun ω' ↦ (F t ω' s - P[fun ω'' ↦ F t ω'' s | ℱ t] ω') ^ 2 | ℱ t] ω ≤
        K * (1 + ‖Δ t ω‖) ^ 2)
    (t : ℕ) (s : S) :
    P[fun ω' ↦ asyncNormIter P ℱ α Δ F (t + 1) ω' s ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ (1 - asyncClampStep α t ω s) * asyncNormIter P ℱ α Δ F t ω s ^ 2 +
        K * asyncClampStep α t ω s ^ 2 := by
  let a : Ω → ℝ := fun ω ↦ asyncClampStep α t ω s
  let W : Ω → ℝ := fun ω ↦ asyncNormIter P ℱ α Δ F t ω s
  let wHat : Ω → ℝ := fun ω ↦ asyncNormNoise P ℱ Δ F t ω s
  have ha_sm : StronglyMeasurable[ℱ t] a := stronglyMeasurable_asyncClampStep hℱ_α t s
  have hW_sm : StronglyMeasurable[ℱ t] W := stronglyMeasurable_asyncNormIter hℱ_α hℱ_Δ hℱ_F t s
  have hW_L2 : MemLp W 2 P := memLp_two_asyncNormIter hℱ_α hℱ_Δ hℱ_F hF_L2 t s
  have hwhat_L2 : MemLp wHat 2 P := memLp_two_asyncNormNoise hℱ_Δ hℱ_F hF_L2 t s
  let T1 : Ω → ℝ := fun ω ↦ (1 - a ω) ^ 2 * W ω ^ 2
  let g : Ω → ℝ := fun ω ↦ 2 * (1 - a ω) * a ω * W ω
  let T2 : Ω → ℝ := fun ω ↦ g ω * wHat ω
  let T3 : Ω → ℝ := fun ω ↦ a ω ^ 2 * wHat ω ^ 2
  have hT1_sm : StronglyMeasurable[ℱ t] T1 :=
    ((stronglyMeasurable_const.sub ha_sm).pow 2).mul (hW_sm.pow 2)
  have hT1_int : Integrable T1 P := by
    refine hW_L2.integrable_sq.mono' (hT1_sm.mono (ℱ.le t)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have h0 : 0 ≤ a ω := asyncClampStep_nonneg α t ω s
    have h1 : a ω ≤ 1 := asyncClampStep_le_one α t ω s
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hg_sm : StronglyMeasurable[ℱ t] g :=
    (((stronglyMeasurable_const.mul (stronglyMeasurable_const.sub ha_sm)).mul ha_sm).mul hW_sm)
  have hg_L2 : MemLp g 2 P := by
    refine (hW_L2.const_mul 2).mono (hg_sm.mono (ℱ.le t)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have h0 : 0 ≤ a ω := asyncClampStep_nonneg α t ω s
    have h1 : a ω ≤ 1 := asyncClampStep_le_one α t ω s
    have h1aa : (1 - a ω) * a ω ≤ 1 := by nlinarith
    have hg_abs : ‖g ω‖ = 2 * (1 - a ω) * a ω * |W ω| := by
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
        abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg h0]
    have h2W_abs : ‖2 * W ω‖ = 2 * |W ω| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
    calc ‖g ω‖ = ((1 - a ω) * a ω) * (2 * |W ω|) := by rw [hg_abs]; ring
      _ ≤ 1 * (2 * |W ω|) := mul_le_mul_of_nonneg_right h1aa (by positivity)
      _ = ‖2 * W ω‖ := by rw [one_mul, h2W_abs]
  have hT2_int : Integrable T2 P := hg_L2.integrable_mul hwhat_L2
  have hT3_int : Integrable T3 P := by
    refine hwhat_L2.integrable_sq.mono'
      (((ha_sm.pow 2).mono (ℱ.le t)).aestronglyMeasurable.mul
        (hwhat_L2.integrable_sq.aestronglyMeasurable))
      (ae_of_all _ fun ω ↦ ?_)
    have h0 : 0 ≤ a ω := asyncClampStep_nonneg α t ω s
    have h1 : a ω ≤ 1 := asyncClampStep_le_one α t ω s
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hexp : (fun ω' ↦ asyncNormIter P ℱ α Δ F (t + 1) ω' s ^ 2) = (T1 + T2) + T3 := by
    ext ω
    dsimp only [Pi.add_apply, T1, T2, T3, g, a, W, wHat]
    rw [asyncNormIter_succ]
    ring
  rw [hexp]
  have hadd1 := condExp_add (hT1_int.add hT2_int) hT3_int (ℱ t)
  have hadd2 := condExp_add hT1_int hT2_int (ℱ t)
  have hT1_ce := condExp_of_stronglyMeasurable (ℱ.le t) hT1_sm hT1_int
  have hT2_ce : P[T2 | ℱ t] =ᵐ[P] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left hg_sm hT2_int
      (hwhat_L2.integrable one_le_two)).trans ?_
    filter_upwards [condExp_asyncNormNoise_ae_eq_zero hℱ_Δ hℱ_F hF_L2 t s] with ω hω
    simp only [Pi.mul_apply, Pi.zero_apply] at hω ⊢
    rw [hω, mul_zero]
  have hT3_ce : P[T3 | ℱ t] ≤ᵐ[P] fun ω ↦ K * a ω ^ 2 := by
    have hT3_eq : T3 = (a ^ 2) * (fun ω ↦ wHat ω ^ 2) := funext fun ω ↦ by simp [T3]
    have hpull := condExp_mul_of_stronglyMeasurable_left (ha_sm.pow 2) (hT3_eq ▸ hT3_int)
      hwhat_L2.integrable_sq
    rw [← hT3_eq] at hpull
    filter_upwards [hpull, condExp_asyncNormNoise_sq_ae_le hℱ_Δ hℱ_F hF_L2 hK_nn hcond_var t s]
      with ω hω hle
    rw [hω, Pi.mul_apply, Pi.pow_apply]
    calc a ω ^ 2 * P[fun ω' ↦ wHat ω' ^ 2 | ℱ t] ω ≤ a ω ^ 2 * K :=
          mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = K * a ω ^ 2 := mul_comm _ _
  filter_upwards [hadd1, hadd2, hT2_ce, hT3_ce] with ω h1 h2 hT2ω hT3ω
  simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 hT2ω
  rw [h1, h2, hT1_ce, hT2ω, add_zero]
  have h0 : 0 ≤ a ω := asyncClampStep_nonneg α t ω s
  have h1a : a ω ≤ 1 := asyncClampStep_le_one α t ω s
  have hsq_le : (1 - a ω) ^ 2 ≤ 1 - a ω := by nlinarith
  have hT1_le : T1 ω ≤ (1 - a ω) * W ω ^ 2 :=
    mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  exact add_le_add hT1_le hT3ω

private lemma ae_tendsto_asyncNormIter_zero [Fintype S] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {α Δ F : ℕ → Ω → S → ℝ} {K : ℝ}
    (hℱ_α : ∀ t, Measurable[ℱ t] (α t)) (hℱ_Δ : ∀ t, Measurable[ℱ t] (Δ t))
    (hℱ_F : ∀ t, Measurable[ℱ (t + 1)] (F t)) (hF_L2 : ∀ t s, MemLp (fun ω ↦ F t ω s) 2 P)
    (hα_nonneg : ∀ t, ∀ᵐ ω ∂P, ∀ s, 0 ≤ α t ω s)
    (hα_le_one : ∀ t, ∀ᵐ ω ∂P, ∀ s, α t ω s ≤ 1)
    (hα_div : ∀ᵐ ω ∂P, ∀ s, ¬ Summable (fun t ↦ α t ω s))
    (hα_sq : ∀ᵐ ω ∂P, ∀ s, Summable (fun t ↦ α t ω s ^ 2))
    (hK_nn : 0 ≤ K)
    (hcond_var : ∀ t, ∀ᵐ ω ∂P, ∀ s,
      P[fun ω' ↦ (F t ω' s - P[fun ω'' ↦ F t ω'' s | ℱ t] ω') ^ 2 | ℱ t] ω ≤
        K * (1 + ‖Δ t ω‖) ^ 2) :
    ∀ᵐ ω ∂P, ∀ s, Tendsto (fun t ↦ asyncNormIter P ℱ α Δ F t ω s) atTop (𝓝 0) := by
  have hs_conv : ∀ s : S, ∀ᵐ ω ∂P,
      Tendsto (fun t ↦ asyncNormIter P ℱ α Δ F t ω s) atTop (𝓝 0) := by
    intro s
    let V : ℕ → Ω → ℝ := fun t ω ↦ asyncNormIter P ℱ α Δ F t ω s ^ 2
    let D : ℕ → Ω → ℝ := fun t ω ↦ asyncClampStep α t ω s * V t ω
    let ξ : ℕ → Ω → ℝ := fun t ω ↦ K * asyncClampStep α t ω s ^ 2
    have hV_sm : StronglyAdapted ℱ V := fun t ↦
      (stronglyMeasurable_asyncNormIter hℱ_α hℱ_Δ hℱ_F t s).pow 2
    have hD_sm : StronglyAdapted ℱ D := fun t ↦
      (stronglyMeasurable_asyncClampStep hℱ_α t s).mul (hV_sm t)
    have hξ_sm : StronglyAdapted ℱ ξ := fun t ↦
      stronglyMeasurable_const.mul ((stronglyMeasurable_asyncClampStep hℱ_α t s).pow 2)
    have hV_int : ∀ t, Integrable (V t) P := fun t ↦
      (memLp_two_asyncNormIter hℱ_α hℱ_Δ hℱ_F hF_L2 t s).integrable_sq
    have hRS : IsAlmostSupermartingale V 0 D ξ ℱ P := by
      refine isAlmostSupermartingale_iff.mpr ⟨hV_sm, stronglyAdapted_zero ℝ ℱ, hD_sm, hξ_sm,
        hV_int, fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _, fun _ ↦ EventuallyLE.rfl,
        fun t ↦ ae_of_all _ fun ω ↦ mul_nonneg (asyncClampStep_nonneg α t ω s) (sq_nonneg _),
        fun t ↦ ae_of_all _ fun ω ↦ mul_nonneg hK_nn (sq_nonneg _), fun t ↦ ?_⟩
      filter_upwards [condExp_asyncNormIter_succ_sq_ae_le hℱ_α hℱ_Δ hℱ_F hF_L2 hK_nn hcond_var t s]
        with ω hω
      dsimp only [V, D, ξ] at hω ⊢
      simp only [Pi.zero_apply, add_zero, one_mul]
      linarith
    filter_upwards [hRS.ae_summable_and_exists_tendsto_on_event,
      ae_all_iff.mpr hα_nonneg, ae_all_iff.mpr hα_le_one, hα_div, hα_sq]
      with ω hω h0 h1 hdiv hsq
    have hα_eq : ∀ t, asyncClampStep α t ω s = α t ω s := fun t ↦
      asyncClampStep_eq_of_mem α (h0 t s) (h1 t s)
    have hξ_sum : Summable (fun t ↦ ξ t ω) := by
      have heq : (fun t ↦ ξ t ω) = fun t ↦ K * α t ω s ^ 2 := by
        ext t; dsimp only [ξ]; rw [hα_eq t]
      rw [heq]
      exact (hsq s).mul_left K
    obtain ⟨hD_sum, v, hv_nn, hv_lim⟩ := hω summable_zero hξ_sum
    have hv_zero : v = 0 := by
      by_contra hne
      have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hne)
      have hev : ∀ᶠ t in atTop, v / 2 ≤ V t ω :=
        hv_lim.eventually (le_mem_nhds (half_lt_self hv_pos))
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      have hsum_tail : Summable (fun t ↦ (v / 2) * α (t + N) ω s) := by
        refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (by positivity) (h0 (t + N) s))
          (fun t ↦ ?_) ((summable_nat_add_iff N).mpr hD_sum)
        dsimp only [D]
        rw [hα_eq (t + N), mul_comm]
        exact mul_le_mul_of_nonneg_left (hN (t + N) (Nat.le_add_left N t)) (h0 (t + N) s)
      have hsum_shift : Summable (fun t ↦ α (t + N) ω s) := by
        have hpos2 : (v / 2) ≠ 0 := by positivity
        exact (hsum_tail.mul_left (v / 2)⁻¹).congr fun t ↦ inv_mul_cancel_left₀ hpos2 _
      exact hdiv s ((summable_nat_add_iff N).mp hsum_shift)
    rw [hv_zero] at hv_lim
    have hsqrt : Tendsto (fun t ↦ √(V t ω)) atTop (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hv_lim
    rw [Real.sqrt_zero] at hsqrt
    have habs : Tendsto (fun t ↦ |asyncNormIter P ℱ α Δ F t ω s|) atTop (𝓝 0) :=
      hsqrt.congr fun t ↦ Real.sqrt_sq_eq_abs _
    exact tendsto_zero_iff_norm_tendsto_zero.mpr habs
  exact ae_all_iff.mpr hs_conv

end StochasticHelpers

/-! ### Deterministic samplewise Abel summation, boundedness, and contraction iteration -/

section DeterministicSamplewise

private def detRestartedIter {S : Type*} (a g : ℕ → S → ℝ) (T : ℕ) : ℕ → S → ℝ
  | 0, _ => 0
  | t + 1, s => if t < T then 0 else (1 - a t s) * detRestartedIter a g T t s + a t s * g t s

private lemma detRestartedIter_eq_zero_of_le {S : Type*} (a g : ℕ → S → ℝ) {T t : ℕ}
    (ht : t ≤ T) (s : S) :
    detRestartedIter a g T t s = 0 := by
  cases t with
  | zero => rfl
  | succ k =>
    have hk : k < T := Nat.lt_of_succ_le ht
    simp [detRestartedIter, hk]

private lemma detRestartedIter_succ_of_le {S : Type*} (a g : ℕ → S → ℝ) {T t : ℕ}
    (ht : T ≤ t) (s : S) :
    detRestartedIter a g T (t + 1) s =
      (1 - a t s) * detRestartedIter a g T t s + a t s * g t s := by
  have hnot : ¬ t < T := Nat.not_lt.mpr ht
  simp [detRestartedIter, hnot]

private lemma abs_sub_detRestartedIter_le {S : Type*} {a wHat W : ℕ → S → ℝ}
    (ha0 : ∀ t s, 0 ≤ a t s) (ha1 : ∀ t s, a t s ≤ 1)
    (hW_rec : ∀ t s, W (t + 1) s = (1 - a t s) * W t s + a t s * wHat t s)
    (T : ℕ) {t : ℕ} (ht : T ≤ t) (s : S) :
    |W t s - detRestartedIter a wHat T t s| ≤ |W T s| := by
  induction t, ht using Nat.le_induction with
  | base => rw [detRestartedIter_eq_zero_of_le _ _ le_rfl, sub_zero]
  | succ k hk ih =>
    rw [hW_rec k s, detRestartedIter_succ_of_le a wHat hk s]
    have hdiff : ((1 - a k s) * W k s + a k s * wHat k s) -
        ((1 - a k s) * detRestartedIter a wHat T k s + a k s * wHat k s) =
        (1 - a k s) * (W k s - detRestartedIter a wHat T k s) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr (ha1 k s))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ha0 k s])).trans ih

private lemma abs_detRestartedIter_le {S : Type*} {a wHat W : ℕ → S → ℝ}
    (ha0 : ∀ t s, 0 ≤ a t s) (ha1 : ∀ t s, a t s ≤ 1)
    (hW_rec : ∀ t s, W (t + 1) s = (1 - a t s) * W t s + a t s * wHat t s)
    {T : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hW_bd : ∀ k ≥ T, ∀ s, |W k s| ≤ ε)
    (t : ℕ) (s : S) :
    |detRestartedIter a wHat T t s| ≤ 2 * ε := by
  by_cases ht : t ≤ T
  · rw [detRestartedIter_eq_zero_of_le _ _ ht, abs_zero]
    linarith
  · have hTt : T ≤ t := Nat.le_of_not_le ht
    have h1 : |detRestartedIter a wHat T t s| ≤
        |W t s| + |W t s - detRestartedIter a wHat T t s| := by
      calc |detRestartedIter a wHat T t s|
          = |W t s + (-(W t s - detRestartedIter a wHat T t s))| := by congr 1; ring
        _ ≤ |W t s| + |-(W t s - detRestartedIter a wHat T t s)| := abs_add_le _ _
        _ = |W t s| + |W t s - detRestartedIter a wHat T t s| := by rw [abs_neg]
    have h2 := abs_sub_detRestartedIter_le ha0 ha1 hW_rec T hTt s
    linarith [hW_bd t hTt s, hW_bd T le_rfl s]

private lemma sum_Ico_sub_prev_le {b : ℕ → ℝ} (hb_nn : ∀ t, 0 ≤ b t)
    {T t : ℕ} (ht : T ≤ t) :
    ∑ k ∈ Finset.Ico T t, (b k - b (k - 1)) ≤ b (t - 1) := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty]
    exact hb_nn _
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, Nat.add_sub_cancel k 1]
    linarith

private lemma abs_abel_sub_le {S : Type*} {a w : ℕ → S → ℝ} {b : ℕ → ℝ}
    (ha0 : ∀ t s, 0 ≤ a t s) (ha1 : ∀ t s, a t s ≤ 1)
    (hb_pos : ∀ t, 0 < b t) (hb_mono : Monotone b)
    (T : ℕ) {t : ℕ} (ht : T ≤ t) (s : S) :
    |detRestartedIter a w T t s - b (t - 1) * detRestartedIter a (fun k s' ↦ w k s' / b k) T t s| ≤
      ∑ k ∈ Finset.Ico T t,
        (b k - b (k - 1)) * |detRestartedIter a (fun k s' ↦ w k s' / b k) T k s| := by
  induction t, ht using Nat.le_induction with
  | base =>
    simp [detRestartedIter_eq_zero_of_le _ _ le_rfl]
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, Nat.add_sub_cancel k 1]
    rw [detRestartedIter_succ_of_le a w hk s, detRestartedIter_succ_of_le a _ hk s]
    have hbk_ne : b k ≠ 0 := (hb_pos k).ne'
    have hident :
        ((1 - a k s) * detRestartedIter a w T k s + a k s * w k s) -
          b k * ((1 - a k s) * detRestartedIter a (fun j s' ↦ w j s' / b j) T k s +
            a k s * (w k s / b k)) =
          (1 - a k s) * ((detRestartedIter a w T k s -
            b (k - 1) * detRestartedIter a (fun j s' ↦ w j s' / b j) T k s) -
            (b k - b (k - 1)) * detRestartedIter a (fun j s' ↦ w j s' / b j) T k s) := by
      field_simp [hbk_ne]
      ring
    rw [hident, abs_mul, abs_of_nonneg (sub_nonneg.mpr (ha1 k s))]
    have hmul1 : (1 - a k s) * |(detRestartedIter a w T k s -
        b (k - 1) * detRestartedIter a (fun j s' ↦ w j s' / b j) T k s) -
        (b k - b (k - 1)) * detRestartedIter a (fun j s' ↦ w j s' / b j) T k s| ≤
        |(detRestartedIter a w T k s -
          b (k - 1) * detRestartedIter a (fun j s' ↦ w j s' / b j) T k s) -
          (b k - b (k - 1)) * detRestartedIter a (fun j s' ↦ w j s' / b j) T k s| :=
      mul_le_of_le_one_left (abs_nonneg _) (by linarith [ha0 k s])
    have htri : |(detRestartedIter a w T k s -
        b (k - 1) * detRestartedIter a (fun j s' ↦ w j s' / b j) T k s) -
        (b k - b (k - 1)) * detRestartedIter a (fun j s' ↦ w j s' / b j) T k s| ≤
        |detRestartedIter a w T k s -
          b (k - 1) * detRestartedIter a (fun j s' ↦ w j s' / b j) T k s| +
        |(b k - b (k - 1)) * detRestartedIter a (fun j s' ↦ w j s' / b j) T k s| := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have hdb : 0 ≤ b k - b (k - 1) := sub_nonneg.mpr (hb_mono (Nat.sub_le k 1))
    rw [abs_mul, abs_of_nonneg hdb] at htri
    exact hmul1.trans (htri.trans (add_le_add ih le_rfl))

private lemma abs_detUnnormNoise_le {S : Type*} {a w W : ℕ → S → ℝ} {b : ℕ → ℝ}
    (ha0 : ∀ t s, 0 ≤ a t s) (ha1 : ∀ t s, a t s ≤ 1)
    (hb_pos : ∀ t, 0 < b t) (hb_mono : Monotone b)
    (hW_rec : ∀ t s, W (t + 1) s = (1 - a t s) * W t s + a t s * (w t s / b t))
    {T : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hW_bd : ∀ k ≥ T, ∀ s, |W k s| ≤ ε)
    {t : ℕ} (ht : T ≤ t) (s : S) :
    |detRestartedIter a w T t s| ≤ 4 * ε * b (t - 1) := by
  let WT := detRestartedIter a (fun k s' ↦ w k s' / b k) T
  let Z := detRestartedIter a w T
  have hWT_bd : ∀ k s', |WT k s'| ≤ 2 * ε :=
    abs_detRestartedIter_le ha0 ha1 hW_rec hε hW_bd
  have habel := @abs_abel_sub_le S a w b ha0 ha1 hb_pos hb_mono T t ht s
  have hsum_le :
      ∑ k ∈ Finset.Ico T t, (b k - b (k - 1)) * |WT k s| ≤ (2 * ε) * b (t - 1) := by
    calc ∑ k ∈ Finset.Ico T t, (b k - b (k - 1)) * |WT k s|
        ≤ ∑ k ∈ Finset.Ico T t, (b k - b (k - 1)) * (2 * ε) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hWT_bd k s) (sub_nonneg.mpr (hb_mono (Nat.sub_le k 1)))
      _ = (∑ k ∈ Finset.Ico T t, (b k - b (k - 1))) * (2 * ε) := (Finset.sum_mul _ _ _).symm
      _ ≤ b (t - 1) * (2 * ε) :=
          mul_le_mul_of_nonneg_right
            (sum_Ico_sub_prev_le (fun k ↦ (hb_pos k).le) ht) (by positivity)
      _ = (2 * ε) * b (t - 1) := mul_comm _ _
  have hZ_tri : |Z t s| ≤ |b (t - 1) * WT t s| + |Z t s - b (t - 1) * WT t s| := by
    calc |Z t s| = |b (t - 1) * WT t s + (Z t s - b (t - 1) * WT t s)| := by
          congr 1; ring
      _ ≤ |b (t - 1) * WT t s| + |Z t s - b (t - 1) * WT t s| := abs_add_le _ _
  have hbWT : |b (t - 1) * WT t s| ≤ (2 * ε) * b (t - 1) := by
    rw [abs_mul, abs_of_pos (hb_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hWT_bd t s) (hb_pos _).le
  have hZ_abel : |Z t s - b (t - 1) * WT t s| ≤ (2 * ε) * b (t - 1) := habel.trans hsum_le
  linarith

private lemma detRunningBound_ge_one {S : Type*} [Fintype S] {Δ : ℕ → S → ℝ} {b : ℕ → ℝ}
    (hb_def : ∀ t, b t = 1 + Finset.sup' (Finset.range (t + 1))
      ⟨0, Finset.mem_range.2 t.succ_pos⟩ (fun k ↦ ‖Δ k‖)) (t : ℕ) :
    1 ≤ b t := by
  rw [hb_def t]
  have h0 : 0 ≤ Finset.sup' (Finset.range (t + 1)) ⟨0, Finset.mem_range.2 t.succ_pos⟩
      (fun k ↦ ‖Δ k‖) :=
    (norm_nonneg _).trans (Finset.le_sup' (fun k ↦ ‖Δ k‖) (Finset.mem_range.2 t.succ_pos))
  linarith

private lemma detRunningBound_mono {S : Type*} [Fintype S] {Δ : ℕ → S → ℝ} {b : ℕ → ℝ}
    (hb_def : ∀ t, b t = 1 + Finset.sup' (Finset.range (t + 1))
      ⟨0, Finset.mem_range.2 t.succ_pos⟩ (fun k ↦ ‖Δ k‖)) :
    Monotone b := fun i j hij ↦ by
  rw [hb_def i, hb_def j]
  gcongr
  exact Finset.sup'_mono (fun k ↦ ‖Δ k‖) (Finset.range_mono (Nat.succ_le_succ hij))
    ⟨0, Finset.mem_range.2 i.succ_pos⟩

private lemma detRunningBound_one_add_norm_le {S : Type*} [Fintype S] {Δ : ℕ → S → ℝ}
    {b : ℕ → ℝ} (hb_def : ∀ t, b t = 1 + Finset.sup' (Finset.range (t + 1))
      ⟨0, Finset.mem_range.2 t.succ_pos⟩ (fun k ↦ ‖Δ k‖)) {k t : ℕ} (hkt : k ≤ t) :
    1 + ‖Δ k‖ ≤ b t := by
  rw [hb_def t]
  linarith [Finset.le_sup' (fun j ↦ ‖Δ j‖) (Finset.mem_range.2 (Nat.lt_succ_of_le hkt))]

private lemma det_runningBound_bdd {S : Type*} [Fintype S] {a Δ F m w : ℕ → S → ℝ}
    {c b : ℕ → ℝ} {W : ℕ → S → ℝ} {β : ℝ}
    (ha0 : ∀ t s, 0 ≤ a t s) (ha1 : ∀ t s, a t s ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb_def : ∀ t, b t = 1 + Finset.sup' (Finset.range (t + 1))
      ⟨0, Finset.mem_range.2 t.succ_pos⟩ (fun k ↦ ‖Δ k‖))
    (hrec : ∀ t s, Δ (t + 1) s = (1 - a t s) * Δ t s + a t s * F t s)
    (hw_eq : ∀ t s, w t s = F t s - m t s)
    (hm_le : ∀ t s, |m t s| ≤ β * ‖Δ t‖ + c t)
    (hW_rec : ∀ t s, W (t + 1) s = (1 - a t s) * W t s + a t s * (w t s / b t))
    (hc_lim : Tendsto c atTop (𝓝 0))
    (hW_lim : ∀ s, Tendsto (fun t ↦ W t s) atTop (𝓝 0)) :
    ∃ Binf ≥ 1, ∀ t, b t ≤ Binf := by
  have hb_ge1 : ∀ t, 1 ≤ b t := detRunningBound_ge_one hb_def
  have hb_pos : ∀ t, 0 < b t := fun t ↦ by linarith [hb_ge1 t]
  have hb_mono : Monotone b := detRunningBound_mono hb_def
  have h1_norm_le : ∀ {k t : ℕ}, k ≤ t → 1 + ‖Δ k‖ ≤ b t := detRunningBound_one_add_norm_le hb_def
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hεW_pos : 0 < (1 - β) / 32 := by linarith
  have hεc_pos : 0 < (1 - β) / 16 := by linarith
  have hev_W : ∀ᶠ t in atTop, ∀ s, |W t s| ≤ (1 - β) / 32 := by
    refine eventually_all.mpr fun s ↦ ?_
    have habs : Tendsto (fun t ↦ |W t s|) atTop (𝓝 0) := by
      simpa only [abs_zero] using (hW_lim s).abs
    filter_upwards [habs.eventually (gt_mem_nhds hεW_pos)] with t ht using ht.le
  have hev_c : ∀ᶠ t in atTop, |c t| ≤ (1 - β) / 16 := by
    have habs : Tendsto (fun t ↦ |c t|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hc_lim.abs
    filter_upwards [habs.eventually (gt_mem_nhds hεc_pos)] with t ht using ht.le
  obtain ⟨T, hT⟩ := (hev_W.and hev_c).exists_forall_of_atTop
  have hWT_bd : ∀ k ≥ T, ∀ s, |W k s| ≤ (1 - β) / 32 := fun k hk ↦ (hT k hk).1
  have hc_bd : ∀ k ≥ T, |c k| ≤ (1 - β) / 16 := fun k hk ↦ (hT k hk).2
  let Z := detRestartedIter a w T
  let Δtilde : ℕ → S → ℝ := fun t s ↦ Δ t s - Z t s
  have hZ_bd : ∀ {t N : ℕ}, T ≤ t → t ≤ N → ‖Z t‖ ≤ ((1 - β) / 8) * b N := by
    intro t N ht hN
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (hb_pos N).le)).2 fun s ↦ ?_
    rw [Real.norm_eq_abs]
    have hZ := abs_detUnnormNoise_le ha0 ha1 hb_pos hb_mono hW_rec (by linarith) hWT_bd ht s
    have hbt : b (t - 1) ≤ b N := hb_mono ((Nat.sub_le t 1).trans hN)
    calc |Z t s| ≤ 4 * ((1 - β) / 32) * b (t - 1) := hZ
      _ = ((1 - β) / 8) * b (t - 1) := by ring
      _ ≤ ((1 - β) / 8) * b N := mul_le_mul_of_nonneg_left hbt (by linarith)
  have htilde_rec : ∀ t ≥ T, ∀ s, Δtilde (t + 1) s = (1 - a t s) * Δtilde t s + a t s * m t s := by
    intro t ht s
    dsimp only [Δtilde, Z]
    rw [hrec t s, detRestartedIter_succ_of_le a w ht s, hw_eq t s]
    ring
  have hBN : ∀ N ≥ T, b N ≤ (4 / 3) * (2 + b T) := by
    intro N hNT
    let CN : ℝ := (β / 8) * b N + 1 / 16
    let MN : ℝ := max ‖Δ T‖ CN
    have hMN_nn : 0 ≤ MN := (norm_nonneg _).trans (le_max_left _ _)
    have htilde_le : ∀ t, T ≤ t → t ≤ N → ‖Δtilde t‖ ≤ MN := by
      intro t ht hN
      induction t, ht using Nat.le_induction with
      | base =>
        have hZT : Z T = 0 := funext fun s ↦ detRestartedIter_eq_zero_of_le _ _ le_rfl s
        have hDT : Δtilde T = Δ T := funext fun s ↦ by simp [Δtilde, hZT]
        rw [hDT]
        exact le_max_left _ _
      | succ k hk ih =>
        have hkN : k ≤ N := Nat.le_of_succ_le hN
        have hih := ih hkN
        refine (pi_norm_le_iff_of_nonneg hMN_nn).2 fun s ↦ ?_
        rw [Real.norm_eq_abs, htilde_rec k hk s]
        have hΔk_norm : ‖Δ k‖ ≤ ‖Δtilde k‖ + ‖Z k‖ := by
          have hsum : Δ k = Δtilde k + Z k := funext fun s' ↦ by simp [Δtilde]
          rw [hsum]
          exact norm_add_le _ _
        have hZk := hZ_bd hk hkN
        have hmk : |m k s| ≤ MN := by
          have hc_le : c k ≤ (1 - β) / 16 := (le_abs_self _).trans (hc_bd k hk)
          have hCN_le : CN ≤ MN := le_max_right _ _
          calc |m k s| ≤ β * ‖Δ k‖ + c k := hm_le k s
            _ ≤ β * (MN + ((1 - β) / 8) * b N) + (1 - β) / 16 := by
                have hΔ_bd : ‖Δ k‖ ≤ MN + ((1 - β) / 8) * b N := by linarith
                linarith [mul_le_mul_of_nonneg_left hΔ_bd hβ0]
            _ = β * MN + (1 - β) * CN := by dsimp only [CN]; ring
            _ ≤ β * MN + (1 - β) * MN := by
                gcongr
            _ = MN := by ring
        have h1ak : 0 ≤ 1 - a k s := sub_nonneg.mpr (ha1 k s)
        have htilde_ks : |Δtilde k s| ≤ MN := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm (Δtilde k) s).trans hih
        calc |(1 - a k s) * Δtilde k s + a k s * m k s|
            ≤ |(1 - a k s) * Δtilde k s| + |a k s * m k s| := abs_add_le _ _
          _ = (1 - a k s) * |Δtilde k s| + a k s * |m k s| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1ak, abs_of_nonneg (ha0 k s)]
          _ ≤ (1 - a k s) * MN + a k s * MN :=
              add_le_add (mul_le_mul_of_nonneg_left htilde_ks h1ak)
                (mul_le_mul_of_nonneg_left hmk (ha0 k s))
          _ = MN := by ring
    have hsup_le : ∀ k ∈ Finset.range (N + 1), 1 + ‖Δ k‖ ≤ 2 + b T + (1 / 4) * b N := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkT : k ≤ T
      · linarith [h1_norm_le hkT, hb_pos N]
      · have hTk : T ≤ k := Nat.le_of_not_le hkT
        have hΔk : ‖Δ k‖ ≤ MN + ((1 - β) / 8) * b N := by
          have hsum : Δ k = Δtilde k + Z k := funext fun s' ↦ by simp [Δtilde]
          rw [hsum]
          exact (norm_add_le _ _).trans (add_le_add (htilde_le k hTk hkN) (hZ_bd hTk hkN))
        have hMN_bound : 1 + MN ≤ 2 + b T + (1 / 8) * b N := by
          rcases le_total ‖Δ T‖ CN with hle | hle
          · rw [show MN = CN from max_eq_right hle]
            have hb8 : β * b N ≤ b N := mul_le_of_le_one_left (hb_pos N).le hβ1.le
            dsimp only [CN]
            linarith [hb_ge1 T]
          · rw [show MN = ‖Δ T‖ from max_eq_left hle]
            linarith [h1_norm_le (le_refl T), hb_pos N]
        have h1β8 : ((1 - β) / 8) * b N ≤ (1 / 8) * b N :=
          mul_le_mul_of_nonneg_right (by linarith) (hb_pos N).le
        linarith
    have hbN_le : b N ≤ 2 + b T + (1 / 4) * b N := by
      have hsup' : Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.2 N.succ_pos⟩
          (fun k ↦ ‖Δ k‖) ≤ 1 + b T + (1 / 4) * b N := by
        refine Finset.sup'_le _ _ fun k hk ↦ ?_
        linarith [hsup_le k hk]
      linarith [hb_def N]
    linarith
  refine ⟨(4 / 3) * (2 + b T), by linarith [hb_ge1 T], fun N ↦ ?_⟩
  by_cases hNT : N ≤ T
  · exact (hb_mono hNT).trans (by linarith [hb_ge1 T])
  · exact hBN N (Nat.le_of_not_le hNT)

private lemma det_tendsto_zero {S : Type*} [Fintype S] {a Δ F m w : ℕ → S → ℝ}
    {c b : ℕ → ℝ} {W : ℕ → S → ℝ} {β Binf : ℝ}
    (ha0 : ∀ t s, 0 ≤ a t s) (ha1 : ∀ t s, a t s ≤ 1)
    (ha_ns : ∀ s, ¬ Summable (fun t ↦ a t s))
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hBinf_ge : 1 ≤ Binf)
    (hb_def : ∀ t, b t = 1 + Finset.sup' (Finset.range (t + 1))
      ⟨0, Finset.mem_range.2 t.succ_pos⟩ (fun k ↦ ‖Δ k‖))
    (hb_le : ∀ t, b t ≤ Binf)
    (hrec : ∀ t s, Δ (t + 1) s = (1 - a t s) * Δ t s + a t s * F t s)
    (hw_eq : ∀ t s, w t s = F t s - m t s)
    (hm_le : ∀ t s, |m t s| ≤ β * ‖Δ t‖ + c t)
    (hW_rec : ∀ t s, W (t + 1) s = (1 - a t s) * W t s + a t s * (w t s / b t))
    (hc_lim : Tendsto c atTop (𝓝 0))
    (hW_lim : ∀ s, Tendsto (fun t ↦ W t s) atTop (𝓝 0)) :
    Tendsto Δ atTop (𝓝 0) := by
  have hb_ge1 : ∀ t, 1 ≤ b t := detRunningBound_ge_one hb_def
  have hb_pos : ∀ t, 0 < b t := fun t ↦ by linarith [hb_ge1 t]
  have hb_mono : Monotone b := detRunningBound_mono hb_def
  have hΔ_le_B : ∀ t, ‖Δ t‖ ≤ Binf := fun t ↦ by
    linarith [detRunningBound_one_add_norm_le hb_def (le_refl t), hb_le t]
  rw [Metric.tendsto_atTop]
  intro η hη
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hεW_pos : 0 < (1 - β) * η / (16 * Binf) :=
    div_pos (mul_pos h1β hη) (by linarith : 0 < 16 * Binf)
  have hεc_pos : 0 < (1 - β) / 4 * η :=
    mul_pos (div_pos h1β (by norm_num : (0 : ℝ) < 4)) hη
  have hev_W : ∀ᶠ t in atTop, ∀ s, |W t s| ≤ (1 - β) * η / (16 * Binf) := by
    refine eventually_all.mpr fun s ↦ ?_
    have habs : Tendsto (fun t ↦ |W t s|) atTop (𝓝 0) := by
      simpa only [abs_zero] using (hW_lim s).abs
    filter_upwards [habs.eventually (gt_mem_nhds hεW_pos)] with t ht using ht.le
  have hev_c : ∀ᶠ t in atTop, |c t| ≤ (1 - β) / 4 * η := by
    have habs : Tendsto (fun t ↦ |c t|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hc_lim.abs
    filter_upwards [habs.eventually (gt_mem_nhds hεc_pos)] with t ht using ht.le
  obtain ⟨T, hT⟩ := (hev_W.and hev_c).exists_forall_of_atTop
  have hWT_bd : ∀ k ≥ T, ∀ s, |W k s| ≤ (1 - β) * η / (16 * Binf) := fun k hk ↦ (hT k hk).1
  have hc_bd : ∀ k ≥ T, |c k| ≤ (1 - β) / 4 * η := fun k hk ↦ (hT k hk).2
  let Z := detRestartedIter a w T
  let Δtilde : ℕ → S → ℝ := fun t s ↦ Δ t s - Z t s
  have hZ_bd : ∀ t ≥ T, ‖Z t‖ ≤ (1 - β) / 4 * η := by
    intro t ht
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg h1β.le (by norm_num)) hη.le)).2
      fun s ↦ ?_
    rw [Real.norm_eq_abs]
    have hZ := abs_detUnnormNoise_le ha0 ha1 hb_pos hb_mono hW_rec
      (div_nonneg (mul_nonneg h1β.le hη.le) (by linarith : 0 ≤ 16 * Binf)) hWT_bd ht s
    calc |Z t s| ≤ 4 * ((1 - β) * η / (16 * Binf)) * b (t - 1) := hZ
      _ ≤ 4 * ((1 - β) * η / (16 * Binf)) * Binf :=
          mul_le_mul_of_nonneg_left (hb_le (t - 1))
            (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg h1β.le hη.le)
              (by linarith : 0 ≤ 16 * Binf)))
      _ = (1 - β) / 4 * η := by
          have hBinf_ne : Binf ≠ 0 := by linarith
          field_simp [hBinf_ne]
          norm_num
  have htilde_rec : ∀ t ≥ T, ∀ s, Δtilde (t + 1) s = (1 - a t s) * Δtilde t s + a t s * m t s := by
    intro t ht s
    dsimp only [Δtilde, Z]
    rw [hrec t s, detRestartedIter_succ_of_le a w ht s, hw_eq t s]
    ring
  let rStar : ℝ := (1 + β) / 4 * η
  let D0 : ℝ := Binf + η
  let θ : ℝ := (1 + β) / 2
  have hD0_pos : 0 < D0 := by dsimp only [D0]; linarith
  have hθ_nn : 0 ≤ θ := by dsimp only [θ]; linarith
  have hθ_lt : θ < 1 := by dsimp only [θ]; linarith
  have hstage : ∀ k : ℕ, ∃ M : ℕ, ∀ t ≥ M, ‖Δtilde t‖ ≤ rStar + θ ^ k * D0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨T, fun t ht ↦ ?_⟩
      have hsum : Δtilde t = Δ t - Z t := rfl
      have hle : ‖Δtilde t‖ ≤ Binf + (1 - β) / 4 * η :=
        (norm_sub_le _ _).trans (add_le_add (hΔ_le_B t) (hZ_bd t ht))
      have hr : 0 ≤ rStar := by dsimp only [rStar]; positivity
      have h14 : (1 - β) / 4 * η ≤ η := by nlinarith
      rw [pow_zero, one_mul]
      dsimp only [D0]
      linarith
    | succ k ih =>
      obtain ⟨M, hM⟩ := ih
      let Rk : ℝ := rStar + θ ^ k * D0
      let Bk : ℝ := β * Rk + (1 + β) * (1 - β) / 4 * η
      have hBk_eq : Bk = rStar + β * (θ ^ k * D0) := by
        dsimp only [Bk, Rk, rStar]
        ring
      have hBk_nn : 0 ≤ Bk := by
        rw [hBk_eq]
        have hr : 0 ≤ rStar := by dsimp only [rStar]; positivity
        have hpow : 0 ≤ θ ^ k * D0 := mul_nonneg (pow_nonneg hθ_nn k) hD0_pos.le
        positivity
      have hcoord : ∀ s : S, ∃ Ms : ℕ, ∀ t ≥ Ms,
          max (|Δtilde t s| - Bk) 0 ≤ ((1 - β) / 2) * (θ ^ k * D0) := by
        intro s
        let u : ℕ → ℝ := fun t ↦ max (|Δtilde t s| - Bk) 0
        have hu_tendsto : Tendsto u atTop (𝓝 0) := by
          refine tendsto_zero_of_contraction_perturbation (fun _ ↦ le_max_right _ _)
            (fun t ↦ ha0 t s) (fun _ ↦ le_rfl) (ha_ns s)
            (Eventually.of_forall fun t ↦ ha1 t s) tendsto_const_nhds summable_zero ?_
          rw [eventually_atTop]
          refine ⟨max T M, fun t ht ↦ ?_⟩
          have htT : T ≤ t := (le_max_left T M).trans ht
          have htM : M ≤ t := (le_max_right T M).trans ht
          have hΔt : ‖Δ t‖ ≤ Rk + (1 - β) / 4 * η := by
            have hsum : Δ t = Δtilde t + Z t := funext fun s' ↦ by simp [Δtilde]
            rw [hsum]
            exact (norm_add_le _ _).trans (add_le_add (hM t htM) (hZ_bd t htT))
          have hmt : |m t s| ≤ Bk := by
            have hc_le : c t ≤ (1 - β) / 4 * η := (le_abs_self _).trans (hc_bd t htT)
            calc |m t s| ≤ β * ‖Δ t‖ + c t := hm_le t s
              _ ≤ β * (Rk + (1 - β) / 4 * η) + (1 - β) / 4 * η := by
                  linarith [mul_le_mul_of_nonneg_left hΔt hβ0]
              _ = Bk := by dsimp only [Bk]; ring
          have h1a : 0 ≤ 1 - a t s := sub_nonneg.mpr (ha1 t s)
          have hstep1 : |Δtilde (t + 1) s| - Bk ≤ (1 - a t s) * u t := by
            rw [htilde_rec t htT s]
            have htri : |(1 - a t s) * Δtilde t s + a t s * m t s| ≤
                (1 - a t s) * |Δtilde t s| + a t s * |m t s| := by
              calc |(1 - a t s) * Δtilde t s + a t s * m t s|
                  ≤ |(1 - a t s) * Δtilde t s| + |a t s * m t s| := abs_add_le _ _
                _ = (1 - a t s) * |Δtilde t s| + a t s * |m t s| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg h1a, abs_of_nonneg (ha0 t s)]
            have hm_mul : a t s * |m t s| ≤ a t s * Bk :=
              mul_le_mul_of_nonneg_left hmt (ha0 t s)
            have hle_u : |Δtilde t s| - Bk ≤ u t := le_max_left _ _
            calc |(1 - a t s) * Δtilde t s + a t s * m t s| - Bk
                ≤ (1 - a t s) * |Δtilde t s| + a t s * Bk - Bk := by linarith
              _ = (1 - a t s) * (|Δtilde t s| - Bk) := by ring
              _ ≤ (1 - a t s) * u t := mul_le_mul_of_nonneg_left hle_u h1a
          have hnonneg : 0 ≤ (1 - a t s) * u t := mul_nonneg h1a (le_max_right _ _)
          calc u (t + 1) = max (|Δtilde (t + 1) s| - Bk) 0 := rfl
            _ ≤ (1 - a t s) * u t := max_le hstep1 hnonneg
            _ = (1 - a t s) * u t + a t s * 0 + 0 := by ring
        have hδ_pos : 0 < ((1 - β) / 2) * (θ ^ k * D0) :=
          mul_pos (half_pos h1β) (mul_pos (pow_pos (by dsimp only [θ]; linarith) k) hD0_pos)
        obtain ⟨Ms, hMs⟩ := eventually_atTop.1 (hu_tendsto.eventually (gt_mem_nhds hδ_pos))
        exact ⟨Ms, fun t ht ↦ (hMs t ht).le⟩
      have hev_all : ∀ᶠ t in atTop, ∀ s : S,
          max (|Δtilde t s| - Bk) 0 ≤ ((1 - β) / 2) * (θ ^ k * D0) :=
        eventually_all.mpr fun s ↦ eventually_atTop.2 (hcoord s)
      obtain ⟨M', hM'⟩ := eventually_atTop.1 hev_all
      refine ⟨M', fun t ht ↦ ?_⟩
      have hrhs_nn : 0 ≤ rStar + θ ^ (k + 1) * D0 := by
        have hr : 0 ≤ rStar := by dsimp only [rStar]; positivity
        have hpow : 0 ≤ θ ^ (k + 1) * D0 := mul_nonneg (pow_nonneg hθ_nn _) hD0_pos.le
        linarith
      refine (pi_norm_le_iff_of_nonneg hrhs_nn).2 fun s ↦ ?_
      rw [Real.norm_eq_abs]
      have hsub := (le_max_left (|Δtilde t s| - Bk) 0).trans (hM' t ht s)
      have heq_next : Bk + ((1 - β) / 2) * (θ ^ k * D0) = rStar + θ ^ (k + 1) * D0 := by
        rw [hBk_eq, pow_succ]
        dsimp only [θ]
        ring
      linarith
  have hpow_lim : Tendsto (fun k ↦ θ ^ k * D0) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt).mul_const D0
  have hpow_ev : ∀ᶠ k in atTop, θ ^ k * D0 < (1 - β) / 4 * η :=
    hpow_lim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨k0, hk0⟩ := hpow_ev.exists
  obtain ⟨M, hM⟩ := hstage k0
  refine ⟨max T M, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left T M).trans ht
  have htM : M ≤ t := (le_max_right T M).trans ht
  have htilde_le : ‖Δtilde t‖ ≤ η / 2 := by
    have h1 := hM t htM
    have h2 : rStar + θ ^ k0 * D0 ≤ rStar + (1 - β) / 4 * η := by linarith
    have h3 : rStar + (1 - β) / 4 * η = η / 2 := by dsimp only [rStar]; ring
    linarith
  have hZ_le : ‖Z t‖ ≤ (1 - β) / 4 * η := hZ_bd t htT
  have h1β4 : (1 - β) / 4 * η ≤ η / 4 := by nlinarith
  have hsum : Δ t = Δtilde t + Z t := funext fun s' ↦ by simp [Δtilde]
  rw [dist_zero_right, hsum]
  exact (norm_add_le _ _).trans_lt (by linarith)

end DeterministicSamplewise

/-! ### Main asynchronous stochastic contraction convergence theorems -/

section MainTheorems

/-- **Asynchronous stochastic contraction convergence theorem** (Bertsekas–Tsitsiklis Prop. 4.5 /
Singh–Jaakkola–Littman–Szepesvári Lemma 1): on a finite state space `S` equipped with the native
`Pi` sup norm `‖·‖`, if adapted step sizes `α_t(ω, s) ∈ [0, 1]` satisfy the Robbins–Monro
conditions `∑_t α_t(ω, s) = ∞` and `∑_t α_t(ω, s)^2 < ∞` almost surely for each `s`, and the
iterates `Δ_{t+1}(s) = (1 - α_t(s)) Δ_t(s) + α_t(s) F_t(s)` satisfy the conditional-mean
`β`-contraction bound `|𝔼[F_t(s) | ℱ_t]| ≤ β ‖Δ_t‖ + c_t` with `β ∈ [0, 1)`, `c_t → 0` a.s.,
and quadratic conditional-variance bound `Var(F_t(s) | ℱ_t) ≤ K (1 + ‖Δ_t‖)^2` a.s., then
`Δ_t → 0` almost surely. -/
theorem tendsto_zero_ae_of_async_contraction
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {α Δ F : ℕ → Ω → S → ℝ} {c : ℕ → Ω → ℝ} {β K : ℝ}
    (hℱ_α : ∀ t, Measurable[ℱ t] (α t))
    (hℱ_Δ : ∀ t, Measurable[ℱ t] (Δ t))
    (hℱ_F : ∀ t, Measurable[ℱ (t + 1)] (F t))
    (hF_L2 : ∀ t s, MemLp (fun ω ↦ F t ω s) 2 P)
    (hrec : ∀ t, ∀ᵐ ω ∂P, ∀ s, Δ (t + 1) ω s = (1 - α t ω s) * Δ t ω s + α t ω s * F t ω s)
    (hα_nonneg : ∀ t, ∀ᵐ ω ∂P, ∀ s, 0 ≤ α t ω s)
    (hα_le_one : ∀ t, ∀ᵐ ω ∂P, ∀ s, α t ω s ≤ 1)
    (hα_div : ∀ᵐ ω ∂P, ∀ s, ¬ Summable (fun t ↦ α t ω s))
    (hα_sq : ∀ᵐ ω ∂P, ∀ s, Summable (fun t ↦ α t ω s ^ 2))
    (hβ_nn : 0 ≤ β) (hβ_lt : β < 1)
    (hcond_mean : ∀ t, ∀ᵐ ω ∂P, ∀ s, |P[fun ω' ↦ F t ω' s | ℱ t] ω| ≤ β * ‖Δ t ω‖ + c t ω)
    (hc_lim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ c t ω) atTop (𝓝 0))
    (hK_nn : 0 ≤ K)
    (hcond_var : ∀ t, ∀ᵐ ω ∂P, ∀ s,
      P[fun ω' ↦ (F t ω' s - P[fun ω'' ↦ F t ω'' s | ℱ t] ω') ^ 2 | ℱ t] ω ≤
        K * (1 + ‖Δ t ω‖) ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ Δ t ω) atTop (𝓝 0) := by
  have hW_ae := ae_tendsto_asyncNormIter_zero (P := P) (ℱ := ℱ) (α := α) (Δ := Δ) (F := F)
    hℱ_α hℱ_Δ hℱ_F hF_L2 hα_nonneg hα_le_one hα_div hα_sq hK_nn hcond_var
  filter_upwards [ae_all_iff.mpr hrec, ae_all_iff.mpr hα_nonneg, ae_all_iff.mpr hα_le_one,
    hα_div, ae_all_iff.mpr hcond_mean, hc_lim, hW_ae]
    with ω hrecω h0ω h1ω hdivω hmeanω hclimω hWω
  let a : ℕ → S → ℝ := fun t s ↦ α t ω s
  let m : ℕ → S → ℝ := fun t s ↦ P[fun ω' ↦ F t ω' s | ℱ t] ω
  let w : ℕ → S → ℝ := fun t s ↦ asyncNoise P ℱ F t ω s
  let b : ℕ → ℝ := fun t ↦ asyncRunningBound Δ t ω
  let W : ℕ → S → ℝ := fun t s ↦ asyncNormIter P ℱ α Δ F t ω s
  have hw_eq : ∀ t s, w t s = F t ω s - m t s := fun _ _ ↦ rfl
  have hb_def : ∀ t, b t = 1 + Finset.sup' (Finset.range (t + 1))
      ⟨0, Finset.mem_range.2 t.succ_pos⟩ (fun k ↦ ‖Δ k ω‖) := fun t ↦ rfl
  have hW_rec : ∀ t s, W (t + 1) s = (1 - a t s) * W t s + a t s * (w t s / b t) := by
    intro t s
    dsimp only [W, a, w, b]
    rw [asyncNormIter_succ, asyncClampStep_eq_of_mem α (h0ω t s) (h1ω t s), asyncNormNoise]
  obtain ⟨Binf, hBinf_ge, hBinf_le⟩ := det_runningBound_bdd (fun t s ↦ h0ω t s)
    (fun t s ↦ h1ω t s) hβ_nn hβ_lt hb_def hrecω hw_eq hmeanω hW_rec hclimω hWω
  exact det_tendsto_zero (fun t s ↦ h0ω t s) (fun t s ↦ h1ω t s) hdivω hβ_nn hβ_lt
    hBinf_ge hb_def hBinf_le hrecω hw_eq hmeanω hW_rec hclimω hWω

/-- Sup-norm form of `ProbabilityTheory.tendsto_zero_ae_of_async_contraction`: under the same
hypotheses, `‖Δ t ω‖ → 0` almost surely. -/
theorem tendsto_norm_zero_ae_of_async_contraction
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {α Δ F : ℕ → Ω → S → ℝ} {c : ℕ → Ω → ℝ} {β K : ℝ}
    (hℱ_α : ∀ t, Measurable[ℱ t] (α t))
    (hℱ_Δ : ∀ t, Measurable[ℱ t] (Δ t))
    (hℱ_F : ∀ t, Measurable[ℱ (t + 1)] (F t))
    (hF_L2 : ∀ t s, MemLp (fun ω ↦ F t ω s) 2 P)
    (hrec : ∀ t, ∀ᵐ ω ∂P, ∀ s, Δ (t + 1) ω s = (1 - α t ω s) * Δ t ω s + α t ω s * F t ω s)
    (hα_nonneg : ∀ t, ∀ᵐ ω ∂P, ∀ s, 0 ≤ α t ω s)
    (hα_le_one : ∀ t, ∀ᵐ ω ∂P, ∀ s, α t ω s ≤ 1)
    (hα_div : ∀ᵐ ω ∂P, ∀ s, ¬ Summable (fun t ↦ α t ω s))
    (hα_sq : ∀ᵐ ω ∂P, ∀ s, Summable (fun t ↦ α t ω s ^ 2))
    (hβ_nn : 0 ≤ β) (hβ_lt : β < 1)
    (hcond_mean : ∀ t, ∀ᵐ ω ∂P, ∀ s, |P[fun ω' ↦ F t ω' s | ℱ t] ω| ≤ β * ‖Δ t ω‖ + c t ω)
    (hc_lim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ c t ω) atTop (𝓝 0))
    (hK_nn : 0 ≤ K)
    (hcond_var : ∀ t, ∀ᵐ ω ∂P, ∀ s,
      P[fun ω' ↦ (F t ω' s - P[fun ω'' ↦ F t ω'' s | ℱ t] ω') ^ 2 | ℱ t] ω ≤
        K * (1 + ‖Δ t ω‖) ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖Δ t ω‖) atTop (𝓝 0) := by
  filter_upwards [tendsto_zero_ae_of_async_contraction hℱ_α hℱ_Δ hℱ_F hF_L2 hrec hα_nonneg
    hα_le_one hα_div hα_sq hβ_nn hβ_lt hcond_mean hc_lim hK_nn hcond_var] with ω hω
  exact tendsto_zero_iff_norm_tendsto_zero.mp hω

/-- Almost-sure convergence of `Δ t` to `0` from `ProbabilityTheory.IsAsyncContraction`. -/
theorem IsAsyncContraction.ae_tendsto_zero
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {α Δ F : ℕ → Ω → S → ℝ} {c : ℕ → Ω → ℝ} {β K : ℝ}
    (h : IsAsyncContraction α Δ F c β K ℱ P) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ Δ t ω) atTop (𝓝 0) :=
  tendsto_zero_ae_of_async_contraction h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Almost-sure sup-norm convergence `‖Δ t‖ → 0` from `ProbabilityTheory.IsAsyncContraction`. -/
theorem IsAsyncContraction.ae_tendsto_norm_zero
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {α Δ F : ℕ → Ω → S → ℝ} {c : ℕ → Ω → ℝ} {β K : ℝ}
    (h : IsAsyncContraction α Δ F c β K ℱ P) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖Δ t ω‖) atTop (𝓝 0) :=
  tendsto_norm_zero_ae_of_async_contraction h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end MainTheorems

/-! ### Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private noncomputable def asyncFairCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance isProbabilityMeasure_asyncFairCoin :
    IsProbabilityMeasure asyncFairCoin := by
  constructor
  simp only [asyncFairCoin, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private lemma integral_asyncFairCoin (f : Bool → ℝ) :
    ∫ ω, f ω ∂asyncFairCoin = (1 / 2 : ℝ) * (f false + f true) := by
  rw [asyncFairCoin, integral_smul_measure, integral_add_measure
    (Integrable.of_finite) (Integrable.of_finite),
    integral_dirac, integral_dirac]
  simp

private lemma ae_asyncFairCoin_iff (p : Bool → Prop) :
    (∀ᵐ ω ∂asyncFairCoin, p ω) ↔ ∀ ω : Bool, p ω := by
  constructor
  · intro h ω
    rw [ae_iff] at h
    by_contra hp
    have hpos : 0 < asyncFairCoin {ω' | ¬ p ω'} := by
      have hsing : ({ω} : Set Bool) ⊆ {ω' | ¬ p ω'} := by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hp
      have hm : asyncFairCoin {ω} ≤ asyncFairCoin {ω' | ¬ p ω'} := measure_mono hsing
      have hval : asyncFairCoin {ω} = (1 / 2 : ℝ≥0∞) := by
        cases ω <;> simp [asyncFairCoin, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
      rw [hval] at hm
      exact lt_of_lt_of_le (by norm_num) hm
    exact hpos.ne' h
  · exact ae_of_all _

private def twoStepBoolFiltration : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq t := if t = 0 then ⊥ else ⊤
  mono' _ _ hmn := by
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  le' t := by
    split_ifs <;> simp

private lemma twoStepBoolFiltration_succ (k : ℕ) : twoStepBoolFiltration (k + 1) = ⊤ := rfl

private lemma condExp_top_bool {ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool)} {t : ℕ}
    (ht : ℱ t = ⊤) (f : Bool → ℝ) :
    asyncFairCoin[f | ℱ t] = f := by
  rw [ht]
  exact condExp_of_stronglyMeasurable le_rfl
    (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable Integrable.of_finite

private lemma memLp_two_of_bool {P : Measure Bool} [IsProbabilityMeasure P] (f : Bool → ℝ) :
    MemLp f 2 P := by
  refine (memLp_top_of_bound
    (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable.aestronglyMeasurable
    (max |f false| |f true|) (ae_of_all _ fun ω ↦ ?_)).mono_exponent le_top
  cases ω <;> simp [Real.norm_eq_abs]

private noncomputable def altHarmonicStep (t : ℕ) (_ω : Bool) (s : Bool) : ℝ :=
  if ((t % 2 == 0) == s) then 1 / ((t : ℝ) + 2) else 0

private lemma altHarmonicStep_nonneg (t : ℕ) (ω s : Bool) : 0 ≤ altHarmonicStep t ω s := by
  dsimp only [altHarmonicStep]; split_ifs <;> positivity

private lemma altHarmonicStep_le_one (t : ℕ) (ω s : Bool) : altHarmonicStep t ω s ≤ 1 := by
  dsimp only [altHarmonicStep]; split_ifs
  · exact div_le_one_of_le₀ (by linarith) (by positivity)
  · norm_num

private lemma altHarmonicStep_not_summable (ω s : Bool) :
    ¬ Summable (fun t ↦ altHarmonicStep t ω s) := by
  intro hsum
  cases s with
  | true =>
    have hsub : Summable (fun k ↦ altHarmonicStep (2 * k) ω true) :=
      hsum.comp_injective (fun _ _ h ↦ by omega)
    have heq : (fun k : ℕ ↦ altHarmonicStep (2 * k) ω true) =
        fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) := by
      ext k
      simp only [altHarmonicStep, Nat.mul_mod_right, beq_self_eq_true, ↓reduceIte]
      push_cast; field_simp
    rw [heq] at hsub
    exact (isRobbinsMonroStepSize_one_div_succ.const_mul
      (by norm_num : (0 : ℝ) < 1 / 2)).not_summable hsub
  | false =>
    have hsub : Summable (fun k ↦ altHarmonicStep (2 * k + 1) ω false) :=
      hsum.comp_injective (fun _ _ h ↦ by omega)
    have hle : ∀ k : ℕ, (1 / 2 : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) + 1)) ≤
        altHarmonicStep (2 * k + 1) ω false := by
      intro k
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      simp only [altHarmonicStep, hmod]; norm_num
      rw [one_div, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
      linarith
    exact ((isRobbinsMonroStepSize_one_div_succ.shift 1).const_mul
      (by norm_num : (0 : ℝ) < 1 / 2)).not_summable
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsub)

private lemma altHarmonicStep_summable_sq (ω s : Bool) :
    Summable (fun t ↦ altHarmonicStep t ω s ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
    isRobbinsMonroStepSize_one_div_succ.summable_sq
  have h1 : altHarmonicStep t ω s ≤ 1 / ((t : ℝ) + 1) := by
    dsimp only [altHarmonicStep]; split_ifs
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · positivity
  exact pow_le_pow_left₀ (altHarmonicStep_nonneg t ω s) h1 2

private noncomputable def witnessPosPair : ℕ → (Bool → Bool → ℝ) × (Bool → Bool → ℝ)
  | 0 => (fun _ _ ↦ 1, fun ω _ ↦ (1 / 2 : ℝ) + if ω then 1 else -1)
  | t + 1 =>
    let prev := witnessPosPair t
    let Δnext : Bool → Bool → ℝ := fun ω s ↦
      (1 - altHarmonicStep t ω s) * prev.1 ω s + altHarmonicStep t ω s * prev.2 ω s
    (Δnext, fun ω s ↦ (1 / 2 : ℝ) * Δnext ω (!s))

/-- **Positive non-triviality witness on `Bool`**: on the fair-coin probability space over `Bool`
with two-step filtration (`⊥` at `t = 0`, `⊤` for `t ≥ 1`) and finite coordinate space `S = Bool`,
the alternating-parity asynchronous contraction with `β = 1 / 2`, `K = 1`, `c = 0`, and strictly
positive martingale-difference noise variance `∫ (F_0(true) - 𝔼[F_0(true) | ℱ_0])^2 dP = 1 > 0`
satisfies `IsAsyncContraction` and converges to `0` for every `ω : Bool`. -/
theorem exists_nontrivial_async_contraction_tendsto_zero :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (α Δ F : ℕ → Bool → Bool → ℝ) (c : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧
      IsAsyncContraction α Δ F c (1 / 2) 1 ℱ P ∧
      0 < ∫ ω, (F 0 ω true - P[fun ω' ↦ F 0 ω' true | ℱ 0] ω) ^ 2 ∂P ∧
      ∀ ω, Tendsto (fun t ↦ Δ t ω) atTop (𝓝 0) := by
  let Δ : ℕ → Bool → Bool → ℝ := fun t ↦ (witnessPosPair t).1
  let F : ℕ → Bool → Bool → ℝ := fun t ↦ (witnessPosPair t).2
  have hrec : ∀ t ω s, Δ (t + 1) ω s =
      (1 - altHarmonicStep t ω s) * Δ t ω s + altHarmonicStep t ω s * F t ω s :=
    fun _ _ _ ↦ rfl
  have hF0 : ∀ ω s, F 0 ω s = (1 / 2 : ℝ) + if ω then 1 else -1 := fun _ _ ↦ rfl
  have hFsucc : ∀ k ω s, F (k + 1) ω s = (1 / 2 : ℝ) * Δ (k + 1) ω (!s) := fun _ _ _ ↦ rfl
  have hce0 : ∀ s, asyncFairCoin[fun ω' ↦ F 0 ω' s | twoStepBoolFiltration 0] =
      fun _ ↦ (1 / 2 : ℝ) := fun s ↦ by
    change asyncFairCoin[fun ω' ↦ F 0 ω' s | ⊥] = fun _ ↦ (1 / 2 : ℝ)
    rw [condExp_bot]; ext _; rw [integral_asyncFairCoin]; simp [hF0]; norm_num
  have hnorm0 : ∀ ω, ‖Δ 0 ω‖ = 1 := fun ω ↦ by
    have h0 : Δ 0 ω = fun _ ↦ (1 : ℝ) := rfl
    rw [h0, pi_norm_const]; norm_num
  have hasync : IsAsyncContraction altHarmonicStep Δ F 0 (1 / 2) 1
      twoStepBoolFiltration asyncFairCoin := by
    refine isAsyncContraction_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      have hc : altHarmonicStep t = fun _ s ↦ if ((t % 2 == 0) == s) then
          1 / ((t : ℝ) + 2) else 0 := rfl
      rw [hc]; exact measurable_const
    · intro t
      cases t with
      | zero => change Measurable[⊥] (fun _ _ ↦ (1 : ℝ)); exact measurable_const
      | succ k => change Measurable[⊤] (Δ (k + 1)); exact @Measurable.of_discrete _ _ ⊤ _ _ _
    · exact fun t ↦ @Measurable.of_discrete Bool (Bool → ℝ) ⊤ _ _ _
    · exact fun t s ↦ memLp_two_of_bool (fun ω ↦ F t ω s)
    · exact fun t ↦ ae_of_all _ fun ω s ↦ hrec t ω s
    · exact fun t ↦ ae_of_all _ fun ω s ↦ altHarmonicStep_nonneg t ω s
    · exact fun t ↦ ae_of_all _ fun ω s ↦ altHarmonicStep_le_one t ω s
    · exact ae_of_all _ fun ω s ↦ altHarmonicStep_not_summable ω s
    · exact ae_of_all _ fun ω s ↦ altHarmonicStep_summable_sq ω s
    · norm_num
    · norm_num
    · intro t
      cases t with
      | zero =>
        refine ae_of_all _ fun ω s ↦ ?_
        rw [hce0 s, hnorm0 ω]; simp only [Pi.zero_apply, add_zero]; norm_num
      | succ k =>
        refine ae_of_all _ fun ω s ↦ ?_
        rw [condExp_top_bool (twoStepBoolFiltration_succ k)]
        rw [hFsucc k ω s, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hle := norm_le_pi_norm (Δ (k + 1) ω) (!s)
        rw [Real.norm_eq_abs] at hle
        simp only [Pi.zero_apply, add_zero]
        linarith
    · exact ae_of_all _ fun _ ↦ tendsto_const_nhds
    · norm_num
    · intro t
      cases t with
      | zero =>
        refine ae_of_all _ fun ω s ↦ ?_
        have hfun : (fun ω' ↦ (F 0 ω' s - asyncFairCoin[fun ω'' ↦ F 0 ω'' s |
            twoStepBoolFiltration 0] ω') ^ 2) = fun _ ↦ (1 : ℝ) := by
          ext ω'; rw [hce0 s, hF0 ω' s]; cases ω' <;> norm_num
        rw [hfun, condExp_const (twoStepBoolFiltration.le 0) (1 : ℝ), hnorm0 ω]
        norm_num
      | succ k =>
        refine ae_of_all _ fun ω s ↦ ?_
        have hzero : (fun ω' ↦ (F (k + 1) ω' s - asyncFairCoin[fun ω'' ↦ F (k + 1) ω'' s |
            twoStepBoolFiltration (k + 1)] ω') ^ 2) = 0 := by
          ext ω'
          rw [condExp_top_bool (twoStepBoolFiltration_succ k), sub_self, zero_pow two_ne_zero]
          rfl
        rw [hzero, condExp_zero]; simp only [Pi.zero_apply, one_mul]; positivity
  have hvar_pos : 0 < ∫ ω, (F 0 ω true -
      asyncFairCoin[fun ω' ↦ F 0 ω' true | twoStepBoolFiltration 0] ω) ^ 2 ∂asyncFairCoin := by
    have hfun : (fun ω ↦ (F 0 ω true - asyncFairCoin[fun ω' ↦ F 0 ω' true |
        twoStepBoolFiltration 0] ω) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω; rw [hce0 true, hF0 ω true]; cases ω <;> norm_num
    rw [hfun, integral_const, probReal_univ, one_smul]; norm_num
  exact ⟨asyncFairCoin, twoStepBoolFiltration, altHarmonicStep, Δ, F, 0, inferInstance,
    hasync, hvar_pos, (ae_asyncFairCoin_iff _).1 hasync.ae_tendsto_zero⟩

/-- **Sharpness witness at `β = 1` on `Bool`**: every measurability, $L^2$, recursion,
Robbins–Monro step-size, vanishing-slack, and conditional-variance hypothesis of
`ProbabilityTheory.tendsto_zero_ae_of_async_contraction` holds with `β = 1`, `K = 1`, and `c = 0`
on the fair-coin probability space over `Bool`, yet `‖Δ_t(ω)‖ = 1` for every `t` and `ω`, so
`Δ_t` fails to converge to `0` everywhere and almost surely. -/
theorem exists_async_contraction_fail_of_beta_one :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (α Δ F : ℕ → Bool → Bool → ℝ) (c : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧
      (∀ t, Measurable[ℱ t] (α t)) ∧
      (∀ t, Measurable[ℱ t] (Δ t)) ∧
      (∀ t, Measurable[ℱ (t + 1)] (F t)) ∧
      (∀ t s, MemLp (fun ω ↦ F t ω s) 2 P) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, Δ (t + 1) ω s = (1 - α t ω s) * Δ t ω s + α t ω s * F t ω s) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, 0 ≤ α t ω s) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, α t ω s ≤ 1) ∧
      (∀ᵐ ω ∂P, ∀ s, ¬ Summable (fun t ↦ α t ω s)) ∧
      (∀ᵐ ω ∂P, ∀ s, Summable (fun t ↦ α t ω s ^ 2)) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, |P[fun ω' ↦ F t ω' s | ℱ t] ω| ≤ 1 * ‖Δ t ω‖ + c t ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ c t ω) atTop (𝓝 0)) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s,
        P[fun ω' ↦ (F t ω' s - P[fun ω'' ↦ F t ω'' s | ℱ t] ω') ^ 2 | ℱ t] ω ≤
          1 * (1 + ‖Δ t ω‖) ^ 2) ∧
      (∀ ω, ¬ Tendsto (fun t ↦ Δ t ω) atTop (𝓝 0)) ∧
      ¬ (∀ᵐ ω ∂P, Tendsto (fun t ↦ Δ t ω) atTop (𝓝 0)) := by
  let ℱ := Filtration.const ℕ (⊤ : MeasurableSpace Bool) le_rfl
  let α : ℕ → Bool → Bool → ℝ := fun t _ _ ↦ 1 / ((t : ℝ) + 2)
  let Δ : ℕ → Bool → Bool → ℝ := fun _ ω _ ↦ if ω then (1 : ℝ) else (-1 : ℝ)
  have hnorm_one : ∀ t ω, ‖Δ t ω‖ = 1 := fun t ω ↦ by
    have hconst : Δ t ω = fun _ ↦ if ω then (1 : ℝ) else (-1 : ℝ) := rfl
    rw [hconst, pi_norm_const]; cases ω <;> norm_num
  have hnot_lim : ∀ ω : Bool, ¬ Tendsto (fun t ↦ Δ t ω) atTop (𝓝 0) := fun ω hlim ↦ by
    have hnorm_lim := tendsto_zero_iff_norm_tendsto_zero.mp hlim
    simp_rw [hnorm_one] at hnorm_lim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm_lim)
  have hnot_ae : ¬ (∀ᵐ ω ∂asyncFairCoin, Tendsto (fun t ↦ Δ t ω) atTop (𝓝 0)) := by
    rw [ae_asyncFairCoin_iff]; exact fun h ↦ hnot_lim true (h true)
  refine ⟨asyncFairCoin, ℱ, α, Δ, Δ, 0, inferInstance,
    fun _ ↦ measurable_const,
    fun _ ↦ @Measurable.of_discrete Bool (Bool → ℝ) ⊤ _ _ _,
    fun _ ↦ @Measurable.of_discrete Bool (Bool → ℝ) ⊤ _ _ _,
    fun t s ↦ memLp_two_of_bool (fun ω ↦ Δ t ω s),
    fun t ↦ ae_of_all _ fun ω s ↦ by dsimp only [Δ]; ring,
    fun t ↦ ae_of_all _ fun ω s ↦ by dsimp only [α]; positivity,
    fun t ↦ ae_of_all _ fun ω s ↦ div_le_one_of_le₀ (by linarith) (by positivity),
    ae_of_all _ fun _ _ hsum ↦ (isRobbinsMonroStepSize_one_div_succ.shift 1).not_summable
      (hsum.congr fun t ↦ by dsimp only [α]; push_cast; ring),
    ae_of_all _ fun _ _ ↦ (isRobbinsMonroStepSize_one_div_succ.shift 1).summable_sq.congr
      (fun t ↦ by dsimp only [α]; push_cast; ring),
    ?_, ae_of_all _ fun _ ↦ tendsto_const_nhds, ?_, hnot_lim, hnot_ae⟩
  · intro t; refine ae_of_all _ fun ω s ↦ ?_
    rw [condExp_top_bool rfl, hnorm_one t ω]
    simp only [Pi.zero_apply, add_zero, one_mul]; cases ω <;> norm_num [Δ]
  · intro t; refine ae_of_all _ fun ω s ↦ ?_
    have hzero : (fun ω' ↦ (Δ t ω' s - asyncFairCoin[fun ω'' ↦ Δ t ω'' s | ℱ t] ω') ^ 2) = 0 := by
      ext ω'; rw [condExp_top_bool rfl, sub_self, zero_pow two_ne_zero]; rfl
    rw [hzero, condExp_zero]; simp only [Pi.zero_apply, one_mul]; positivity

end Witnesses

end ProbabilityTheory
