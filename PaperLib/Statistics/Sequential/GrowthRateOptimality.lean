module

public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Conditional E-Variable Processes and Growth-Rate Optimal E-Variables

This module develops discrete-time conditional e-variable processes, their running-product test
supermartingales, and growth-rate optimal (GRO) e-variables on general measurable spaces:

- **Conditional e-variable processes and running products**: `IsConditionalEVariableProcess S ℱ ℋ₀`
  and `runningProductProcess S` (`M 0 = 1`, `M (n + 1) = M n * S n`), proved via predictable
  truncation and monotone convergence to form a test supermartingale (`IsTestSupermartingale`) and
  an e-process (`IsEProcess`) under every `P ∈ ℋ₀`, yielding time-uniform Ville error control
  `P.real {ω | ∃ n, 1 / α ≤ runningProductProcess S n ω} ≤ α`.
- **Growth-rate optimal (GRO) e-variables**: `IsGROEVariable E ℋ₀ Q`, maximizing `∫ ω, log (E ω) ∂Q`
  among all e-variables valid across a composite null `ℋ₀`.
- **Likelihood-ratio optimality, uniqueness, variational RIPr, and i.i.d. products**:
  - `isGROEVariable_of_likelihoodRatio_finset` and `isGROEVariable_of_likelihoodRatio`: whenever a
    likelihood ratio `q / p_W` against a finite convex combination `p_W` of null densities is an
    e-variable across `ℋ₀`, it is `Q`-GRO and unique `Q`-almost everywhere.
  - `isEVariable_of_ripr_minimizer`: if `p₀` minimizes Kullback–Leibler divergence `∫ q log(q / p)`
    over a convex class `ℋ₀` of densities, then `q / p₀` is an e-variable across `ℋ₀`.
  - `isGROEVariable_pi`: under i.i.d. product sampling on `Fin m → Ω`, the coordinatewise product
    of single-step likelihood-ratio e-variables is `Q^{⊗ m}`-GRO.
- **Nontrivial witness**: `exists_nontrivial_gro_eVariable_bool` on `Bool` with distinct Bernoulli
  null and alternative distributions.

## Main declarations

- `ProbabilityTheory.IsConditionalEVariableProcess`, `ProbabilityTheory.runningProductProcess`,
  `ProbabilityTheory.runningProductProcess_eq_prod`.
- `ProbabilityTheory.isTestSupermartingale_runningProductProcess`,
  `ProbabilityTheory.isEProcess_runningProductProcess`,
  `ProbabilityTheory.isEVariable_runningProductProcess`,
  `ProbabilityTheory.measureReal_exists_one_div_le_runningProductProcess`.
- `ProbabilityTheory.IsGROEVariable`,
  `ProbabilityTheory.isGROEVariable_of_likelihoodRatio_finset`,
  `ProbabilityTheory.isGROEVariable_of_likelihoodRatio`,
  `ProbabilityTheory.isEVariable_of_ripr_minimizer`,
  `ProbabilityTheory.isGROEVariable_pi`.
- `ProbabilityTheory.exists_nontrivial_gro_eVariable_bool`.
-/

public section

open Filter Function Set Topology MeasureTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Conditional e-variable processes and running products -/

section ConditionalEProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A discrete-time *conditional e-variable process* relative to a filtration `ℱ` and a composite
null hypothesis `ℋ₀` is a sequence `(S n)_{n ∈ ℕ}` where each `S n` is `ℱ (n + 1)`-measurable,
`P`-almost everywhere nonnegative, `P`-integrable, and satisfies `P[S n | ℱ n] ≤ᵐ[P] 1` for every
`P ∈ ℋ₀`. -/
@[expose]
def IsConditionalEVariableProcess (S : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (ℋ₀ : Set (Measure Ω)) : Prop :=
  (∀ n, StronglyMeasurable[ℱ (n + 1)] (S n)) ∧
    (∀ P ∈ ℋ₀, ∀ n, 0 ≤ᵐ[P] S n) ∧
    (∀ P ∈ ℋ₀, ∀ n, Integrable (S n) P) ∧
    (∀ P ∈ ℋ₀, ∀ n, P[S n | ℱ n] ≤ᵐ[P] 1)

/-- Definitional expansion of `IsConditionalEVariableProcess`. -/
lemma isConditionalEVariableProcess_def (S : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (ℋ₀ : Set (Measure Ω)) :
    IsConditionalEVariableProcess S ℱ ℋ₀ =
      ((∀ n, StronglyMeasurable[ℱ (n + 1)] (S n)) ∧
        (∀ P ∈ ℋ₀, ∀ n, 0 ≤ᵐ[P] S n) ∧
        (∀ P ∈ ℋ₀, ∀ n, Integrable (S n) P) ∧
        (∀ P ∈ ℋ₀, ∀ n, P[S n | ℱ n] ≤ᵐ[P] 1)) :=
  rfl

/-- Characterization of `IsConditionalEVariableProcess`. -/
lemma isConditionalEVariableProcess_iff {S : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {ℋ₀ : Set (Measure Ω)} :
    IsConditionalEVariableProcess S ℱ ℋ₀ ↔
      (∀ n, StronglyMeasurable[ℱ (n + 1)] (S n)) ∧
        (∀ P ∈ ℋ₀, ∀ n, 0 ≤ᵐ[P] S n) ∧
        (∀ P ∈ ℋ₀, ∀ n, Integrable (S n) P) ∧
        (∀ P ∈ ℋ₀, ∀ n, P[S n | ℱ n] ≤ᵐ[P] 1) :=
  Iff.rfl

/-- The running product process starting at `M 0 ω = 1` and updating via
`M (n + 1) ω = M n ω * S n ω`. -/
@[expose]
def runningProductProcess (S : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 1
  | n + 1, ω => runningProductProcess S n ω * S n ω

/-- Definitional recursion for `runningProductProcess`. -/
lemma runningProductProcess_def (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    runningProductProcess S n ω = match n with
      | 0 => 1
      | k + 1 => runningProductProcess S k ω * S k ω := by
  cases n <;> rfl

/-- At time `0`, `runningProductProcess S 0` equals the constant function `1`. -/
@[simp, grind =]
lemma runningProductProcess_zero (S : ℕ → Ω → ℝ) :
    runningProductProcess S 0 = 1 :=
  rfl

/-- One-step multiplicative update for `runningProductProcess`. -/
@[simp, grind =]
lemma runningProductProcess_succ (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    runningProductProcess S (n + 1) ω = runningProductProcess S n ω * S n ω :=
  rfl

/-- Closed-form product representation `∏ k ∈ Finset.range n, S k ω` for
`runningProductProcess`. -/
theorem runningProductProcess_eq_prod (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    runningProductProcess S n ω = ∏ k ∈ Finset.range n, S k ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [runningProductProcess_succ, ih, Finset.prod_range_succ]

/-- Strong `ℱ`-adaptedness of `runningProductProcess S` when each `S n` is
`ℱ (n + 1)`-measurable. -/
theorem stronglyAdapted_runningProductProcess {S : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    (hS : ∀ n, StronglyMeasurable[ℱ (n + 1)] (S n)) :
    StronglyAdapted ℱ (runningProductProcess S) := fun n ↦ by
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n ih => exact (ih.mono (ℱ.mono n.le_succ)).mul (hS n)

/-- Coordinatewise `P`-almost-everywhere nonnegativity of `runningProductProcess S` when each
factor `S n` is `P`-a.e. nonnegative. -/
theorem ae_nonneg_runningProductProcess {S : ℕ → Ω → ℝ} {P : Measure Ω}
    (hS : ∀ n, 0 ≤ᵐ[P] S n) (n : ℕ) :
    0 ≤ᵐ[P] runningProductProcess S n := by
  induction n with
  | zero => exact Eventually.of_forall fun _ ↦ zero_le_one
  | succ n ih => filter_upwards [ih, hS n] with ω h1 h2 using mul_nonneg h1 h2

private lemma lintegral_ofReal_indicator_eq_iSup_trunc_single {P : Measure Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {M F : Ω → ℝ} (hM : StronglyMeasurable[m] M)
    (hF : StronglyMeasurable[mΩ] F) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω, ENNReal.ofReal (s.indicator F ω) ∂P =
      ⨆ k : ℕ, ∫⁻ ω, ENNReal.ofReal ((s ∩ {x | |M x| ≤ k}).indicator F ω) ∂P := by
  let A : ℕ → Set Ω := fun k ↦ s ∩ {x | |M x| ≤ k}
  have hA_m (k : ℕ) : MeasurableSet[m] (A k) :=
    hs.inter (measurableSet_le hM.norm.measurable measurable_const)
  have hmeas (k : ℕ) : Measurable[mΩ] fun ω ↦ ENNReal.ofReal ((A k).indicator F ω) :=
    (hF.indicator (hm (A k) (hA_m k))).measurable.ennreal_ofReal
  have hmono : Monotone fun (k : ℕ) ω ↦ ENNReal.ofReal ((A k).indicator F ω) := by
    intro i j hij ω; dsimp only
    have hsub : A i ⊆ A j := by
      intro x hx
      simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨hx.1, hx.2.trans (Nat.cast_le.2 hij)⟩
    by_cases hxi : ω ∈ A i
    · rw [Set.indicator_of_mem hxi, Set.indicator_of_mem (hsub hxi)]
    · rw [Set.indicator_of_notMem hxi, ENNReal.ofReal_zero]; exact bot_le
  have hsup : (fun ω ↦ ENNReal.ofReal (s.indicator F ω)) =
      fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal ((A k).indicator F ω) := by
    ext ω; by_cases hω : ω ∈ s
    · obtain ⟨k₀, hk₀⟩ := exists_nat_ge |M ω|
      have hmem₀ : ω ∈ A k₀ := ⟨hω, hk₀⟩
      rw [Set.indicator_of_mem hω]
      refine le_antisymm (Set.indicator_of_mem hmem₀ F ▸
        le_iSup (fun k : ℕ ↦ ENNReal.ofReal ((A k).indicator F ω)) k₀) (iSup_le fun k ↦ ?_)
      by_cases hxk : ω ∈ A k
      · rw [Set.indicator_of_mem hxk]
      · rw [Set.indicator_of_notMem hxk, ENNReal.ofReal_zero]; exact bot_le
    · simp [hω, show ∀ k, ω ∉ A k from fun _ hk ↦ hω hk.1]
  rw [hsup, lintegral_iSup hmeas hmono]

private lemma runningProduct_step_le {P : Measure Ω} [IsFiniteMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {M S : Ω → ℝ} (hM_m : StronglyMeasurable[m] M) (hM_int : Integrable M P) (hM_nn : 0 ≤ᵐ[P] M)
    (hS_m : StronglyMeasurable[mΩ] S) (hS_int : Integrable S P) (hS_nn : 0 ≤ᵐ[P] S)
    (hS_cond : P[S | m] ≤ᵐ[P] 1) :
    Integrable (fun ω ↦ M ω * S ω) P ∧
      ∀ s : Set Ω, MeasurableSet[m] s → ∫ ω in s, M ω * S ω ∂P ≤ ∫ ω in s, M ω ∂P := by
  let M' : Ω → ℝ := fun ω ↦ M ω * S ω
  have hM'_m : StronglyMeasurable[mΩ] M' := (hM_m.mono hm).mul hS_m
  have hM'_nn : 0 ≤ᵐ[P] M' := by filter_upwards [hM_nn, hS_nn] with ω h1 h2 using mul_nonneg h1 h2
  have hnn_ind {G : Ω → ℝ} (hG : 0 ≤ᵐ[P] G) (t : Set Ω) : 0 ≤ᵐ[P] t.indicator G := by
    filter_upwards [hG] with ω hω using Set.indicator_nonneg (fun _ _ ↦ hω) ω
  have hbound : ∀ t : Set Ω, MeasurableSet[m] t →
      ∫⁻ ω, ENNReal.ofReal (t.indicator M' ω) ∂P ≤ ENNReal.ofReal (∫ ω, t.indicator M ω ∂P) := by
    intro t ht
    rw [lintegral_ofReal_indicator_eq_iSup_trunc_single hm hM_m hM'_m ht]
    refine iSup_le fun k ↦ ?_
    let A : Set Ω := t ∩ {x | |M x| ≤ k}
    have hA_m : MeasurableSet[m] A :=
      ht.inter (measurableSet_le hM_m.norm.measurable measurable_const)
    let g : Ω → ℝ := A.indicator M
    have hg_m : StronglyMeasurable[m] g := hM_m.indicator hA_m
    have hgS_int : Integrable (g * S) P := by
      refine (hS_int.norm.const_mul (k : ℝ)).mono'
        ((hg_m.mono hm).aestronglyMeasurable.mul hS_int.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      simp only [Pi.mul_apply, norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases hω : ω ∈ A
      · simp only [g, Set.indicator_of_mem hω, Real.norm_eq_abs]; exact hω.2
      · simp only [g, Set.indicator_of_notMem hω, norm_zero]; positivity
    have hrewrite : A.indicator M' = g * S := by
      ext ω; by_cases hω : ω ∈ A <;> simp [A, M', g, hω]
    rw [hrewrite, ← ofReal_integral_eq_lintegral_ofReal hgS_int (hrewrite ▸ hnn_ind hM'_nn A)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← integral_condExp hm (f := g * S)]
    have hce_le : ∫ ω, P[g * S | m] ω ∂P ≤ ∫ ω, A.indicator M ω ∂P := by
      refine integral_mono_ae integrable_condExp (hM_int.indicator (hm A hA_m)) ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hg_m hgS_int hS_int,
        hM_nn, hS_cond] with ω h1 hMω hcondω
      rw [h1, Pi.mul_apply]
      have hg_nn : 0 ≤ g ω := Set.indicator_nonneg (fun _ _ ↦ hMω) ω
      exact (mul_le_mul_of_nonneg_left hcondω hg_nn).trans (by simp [g])
    refine hce_le.trans (integral_mono_ae (hM_int.indicator (hm A hA_m))
      (hM_int.indicator (hm t ht)) ?_)
    filter_upwards [hM_nn] with ω hMω
    by_cases hω : ω ∈ A
    · simp [hω, hω.1]
    · rw [Set.indicator_of_notMem hω]; exact Set.indicator_nonneg (fun _ _ ↦ hMω) ω
  have hM'_int : Integrable M' P :=
    ⟨hM'_m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hM'_nn).mpr <| by
      simpa only [Set.indicator_univ] using
        (hbound Set.univ MeasurableSet.univ).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hM'_int, fun s hs ↦ ?_⟩
  have hof := hbound s hs
  rw [← ofReal_integral_eq_lintegral_ofReal (hM'_int.indicator (hm s hs)) (hnn_ind hM'_nn s),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (hnn_ind hM_nn s)),
    integral_indicator (hm s hs), integral_indicator (hm s hs)] at hof
  exact hof

/-- For every `P ∈ ℋ₀`, the running product of a conditional e-variable process is a test
supermartingale starting at `1`. -/
theorem isTestSupermartingale_runningProductProcess {S : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {ℋ₀ : Set (Measure Ω)} (hS : IsConditionalEVariableProcess S ℱ ℋ₀)
    {P : Measure Ω} [IsProbabilityMeasure P] (hP : P ∈ ℋ₀) :
    IsTestSupermartingale (runningProductProcess S) ℱ P := by
  obtain ⟨hmeas, hnn_all, hint_all, hcond_all⟩ := hS
  have hadp := stronglyAdapted_runningProductProcess hmeas
  have hnn := ae_nonneg_runningProductProcess (hnn_all P hP)
  have hSm (n : ℕ) : StronglyMeasurable[mΩ] (S n) := (hmeas n).mono (ℱ.le (n + 1))
  have hint : ∀ n, Integrable (runningProductProcess S n) P := fun n ↦ by
    induction n with
    | zero => exact integrable_const 1
    | succ n ih =>
      exact (runningProduct_step_le (ℱ.le n) (hadp n) ih (hnn n)
        (hSm n) (hint_all P hP n) (hnn_all P hP n) (hcond_all P hP n)).1
  exact ⟨supermartingale_of_setIntegral_succ_le hadp hint fun n s hs ↦
    (runningProduct_step_le (ℱ.le n) (hadp n) (hint n) (hnn n)
      (hSm n) (hint_all P hP n) (hnn_all P hP n) (hcond_all P hP n)).2 s hs, hnn, by simp⟩

/-- For every `P ∈ ℋ₀`, the running product of a conditional e-variable process is an
e-process. -/
theorem isEProcess_runningProductProcess {S : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {ℋ₀ : Set (Measure Ω)} (hS : IsConditionalEVariableProcess S ℱ ℋ₀)
    {P : Measure Ω} [IsProbabilityMeasure P] (hP : P ∈ ℋ₀) :
    IsEProcess (runningProductProcess S) ℱ P :=
  (isTestSupermartingale_runningProductProcess hS hP).isEProcess

/-- At every deterministic horizon `n`, the running product `runningProductProcess S n` is an
unconditional e-variable under every `P ∈ ℋ₀`. -/
theorem isEVariable_runningProductProcess {S : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {ℋ₀ : Set (Measure Ω)} (hS : IsConditionalEVariableProcess S ℱ ℋ₀)
    {P : Measure Ω} [IsProbabilityMeasure P] (hP : P ∈ ℋ₀) (n : ℕ) :
    IsEVariable (runningProductProcess S n) P :=
  (isEProcess_runningProductProcess hS hP).isEVariable_apply n

/-- Time-uniform Ville safety bound for running products of conditional e-variable processes:
under every `P ∈ ℋ₀`, the probability of ever crossing `1 / α` is at most `α`. -/
theorem measureReal_exists_one_div_le_runningProductProcess {S : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {ℋ₀ : Set (Measure Ω)}
    (hS : IsConditionalEVariableProcess S ℱ ℋ₀)
    {P : Measure Ω} [IsProbabilityMeasure P] (hP : P ∈ ℋ₀) {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ n : ℕ, 1 / α ≤ runningProductProcess S n ω} ≤ α :=
  (isEProcess_runningProductProcess hS hP).measureReal_exists_one_div_le hα

end ConditionalEProcess

/-! ### Growth-Rate Optimal (GRO) E-Variables -/

section GRO

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- An e-variable `E` for a null hypothesis `ℋ₀` is *Growth-Rate Optimal (GRO)* relative to an
alternative distribution `Q` if `E` is valid across `ℋ₀`, `Q`-almost everywhere strictly positive
with `Q`-integrable logarithm, and maximizes `∫ ω, Real.log (E' ω) ∂Q` among all e-variables `E'`
for `ℋ₀` having `∀ᵐ ω ∂Q, 0 < E' ω` and `Integrable (fun ω ↦ Real.log (E' ω)) Q`. -/
@[expose]
def IsGROEVariable (E : Ω → ℝ) (ℋ₀ : Set (Measure Ω)) (Q : Measure Ω) : Prop :=
  (∀ P ∈ ℋ₀, IsEVariable E P) ∧
    (∀ᵐ ω ∂Q, 0 < E ω) ∧
    Integrable (fun ω ↦ Real.log (E ω)) Q ∧
    ∀ E' : Ω → ℝ, (∀ P ∈ ℋ₀, IsEVariable E' P) → (∀ᵐ ω ∂Q, 0 < E' ω) →
      Integrable (fun ω ↦ Real.log (E' ω)) Q →
      ∫ ω, Real.log (E' ω) ∂Q ≤ ∫ ω, Real.log (E ω) ∂Q

/-- Definitional expansion of `IsGROEVariable`. -/
lemma isGROEVariable_def (E : Ω → ℝ) (ℋ₀ : Set (Measure Ω)) (Q : Measure Ω) :
    IsGROEVariable E ℋ₀ Q =
      ((∀ P ∈ ℋ₀, IsEVariable E P) ∧ (∀ᵐ ω ∂Q, 0 < E ω) ∧
        Integrable (fun ω ↦ Real.log (E ω)) Q ∧
        ∀ E' : Ω → ℝ, (∀ P ∈ ℋ₀, IsEVariable E' P) → (∀ᵐ ω ∂Q, 0 < E' ω) →
          Integrable (fun ω ↦ Real.log (E' ω)) Q →
          ∫ ω, Real.log (E' ω) ∂Q ≤ ∫ ω, Real.log (E ω) ∂Q) :=
  rfl

/-- Characterization of `IsGROEVariable`. -/
lemma isGROEVariable_iff {E : Ω → ℝ} {ℋ₀ : Set (Measure Ω)} {Q : Measure Ω} :
    IsGROEVariable E ℋ₀ Q ↔
      (∀ P ∈ ℋ₀, IsEVariable E P) ∧ (∀ᵐ ω ∂Q, 0 < E ω) ∧
        Integrable (fun ω ↦ Real.log (E ω)) Q ∧
        ∀ E' : Ω → ℝ, (∀ P ∈ ℋ₀, IsEVariable E' P) → (∀ᵐ ω ∂Q, 0 < E' ω) →
          Integrable (fun ω ↦ Real.log (E' ω)) Q →
          ∫ ω, Real.log (E' ω) ∂Q ≤ ∫ ω, Real.log (E ω) ∂Q :=
  Iff.rfl

private lemma integral_withDensity_ofReal_eq {μ : Measure Ω} {f g : Ω → ℝ}
    (hf_m : Measurable f) (hf_nn : 0 ≤ᵐ[μ] f) :
    ∫ ω, g ω ∂(μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω))) = ∫ ω, f ω * g ω ∂μ := by
  have h_ae : (fun ω ↦ (ENNReal.ofReal (f ω)).toReal • g ω) =ᵐ[μ] fun ω ↦ f ω * g ω := by
    filter_upwards [hf_nn] with ω hω
    rw [ENNReal.toReal_ofReal hω, smul_eq_mul]
  rw [integral_withDensity_eq_integral_toReal_smul hf_m.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_congr_ae h_ae]

private lemma integrable_withDensity_ofReal_iff {μ : Measure Ω} {f g : Ω → ℝ}
    (hf_m : Measurable f) (hf_nn : 0 ≤ᵐ[μ] f) :
    Integrable g (μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω))) ↔
      Integrable (fun ω ↦ f ω * g ω) μ := by
  rw [integrable_withDensity_iff hf_m.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [hf_nn] with ω hω
  rw [ENNReal.toReal_ofReal hω, mul_comm]

private lemma integrable_finset_sum_aux {ι : Type*} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h_eq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {ι : Type*} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h_eq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h_eq, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Likelihood-Ratio GRO Optimality and Uniqueness**: if `W` is a finite convex combination of
null distributions `P i ∈ ℋ₀` with densities `p i` with respect to `μ`, `Q` has density `q` with
respect to `μ` (`Q ≪ P_W`), and `E = q / p_W` is an e-variable across `ℋ₀` with `Q`-integrable
logarithm, then:
1. `E` achieves unit expectation under every support component `P i` (`i ∈ s`),
2. `E` is `Q`-GRO across `ℋ₀`, and
3. any competing e-variable `E'` achieving the same `Q`-expected log growth agrees with `E`
   `Q`-almost everywhere. -/
theorem isGROEVariable_of_likelihoodRatio_finset {ι : Type*}
    {μ : Measure Ω} {ℋ₀ : Set (Measure Ω)}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {q : Ω → ℝ}
    (hq_m : Measurable q) (hq_nn : 0 ≤ᵐ[μ] q)
    (hQ : Q = μ.withDensity (fun ω ↦ ENNReal.ofReal (q ω)))
    {s : Finset ι} {w : ι → ℝ} (hw_pos : ∀ i ∈ s, 0 < w i) (hw_sum : ∑ i ∈ s, w i = 1)
    {P : ι → Measure Ω} {p : ι → Ω → ℝ}
    (hP_mem : ∀ i ∈ s, P i ∈ ℋ₀)
    (hp_m : ∀ i ∈ s, Measurable (p i)) (hp_nn : ∀ i ∈ s, 0 ≤ᵐ[μ] p i)
    (hP_eq : ∀ i ∈ s, P i = μ.withDensity (fun ω ↦ ENNReal.ofReal (p i ω)))
    (hE_evar : ∀ P₀ ∈ ℋ₀, IsEVariable (fun ω ↦ q ω / ∑ i ∈ s, w i * p i ω) P₀)
    (hac : ∀ᵐ ω ∂μ, q ω ≠ 0 → ∑ i ∈ s, w i * p i ω ≠ 0)
    (hint_log : Integrable (fun ω ↦ Real.log (q ω / ∑ i ∈ s, w i * p i ω)) Q) :
    let pW : Ω → ℝ := fun ω ↦ ∑ i ∈ s, w i * p i ω
    let E : Ω → ℝ := fun ω ↦ q ω / pW ω
    (∀ i ∈ s, ∫ ω, E ω ∂(P i) = 1) ∧
      IsGROEVariable E ℋ₀ Q ∧
      ∀ E' : Ω → ℝ, (∀ P₀ ∈ ℋ₀, IsEVariable E' P₀) → (∀ᵐ ω ∂Q, 0 < E' ω) →
        Integrable (fun ω ↦ Real.log (E' ω)) Q →
        ∫ ω, Real.log (E' ω) ∂Q = ∫ ω, Real.log (E ω) ∂Q → E' =ᵐ[Q] E := by
  classical
  intro pW E
  have hpW_m : Measurable pW :=
    Finset.measurable_fun_sum s fun i hi ↦ (hp_m i hi).const_mul (w i)
  have hpW_nn : 0 ≤ᵐ[μ] pW := by
    have hall : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ w i * p i ω := fun i hi ↦ by
      filter_upwards [hp_nn i hi] with ω hω using mul_nonneg (hw_pos i hi).le hω
    rw [← eventually_all_finset s] at hall
    filter_upwards [hall] with ω hω
    exact Finset.sum_nonneg fun i hi ↦ hω i hi
  let PW : Measure Ω := μ.withDensity (fun ω ↦ ENNReal.ofReal (pW ω))
  have hQ_pos : ∀ᵐ ω ∂Q, 0 < q ω := by
    rw [hQ, ae_withDensity_iff hq_m.ennreal_ofReal]
    filter_upwards [hq_nn] with ω hω hne
    have hq0 : q ω ≠ 0 := fun h0 ↦ hne (by simp [h0])
    exact lt_of_le_of_ne hω (Ne.symm hq0)
  have hac_Q : ∀ᵐ ω ∂Q, q ω ≠ 0 → pW ω ≠ 0 := by
    rw [hQ, ae_withDensity_iff hq_m.ennreal_ofReal]
    filter_upwards [hac] with ω hω _ hq0 using hω hq0
  have hE_pos : ∀ᵐ ω ∂Q, 0 < E ω := by
    have hpW_nn_Q : ∀ᵐ ω ∂Q, 0 ≤ pW ω := by
      rw [hQ, ae_withDensity_iff hq_m.ennreal_ofReal]
      filter_upwards [hpW_nn] with ω hω _ using hω
    filter_upwards [hQ_pos, hac_Q, hpW_nn_Q] with ω hqω hacω hpWω
    exact div_pos hqω (lt_of_le_of_ne hpWω (Ne.symm (hacω hqω.ne')))
  have hEP_int (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ p i ω * E ω) μ :=
    (integrable_withDensity_ofReal_iff (hp_m i hi) (hp_nn i hi)).mp
      (hP_eq i hi ▸ (hE_evar (P i) (hP_mem i hi)).integrable)
  have hEPW_int : Integrable (fun ω ↦ pW ω * E ω) μ := by
    have hsum_eq : (fun ω ↦ pW ω * E ω) = fun ω ↦ ∑ i ∈ s, w i * (p i ω * E ω) := by
      ext ω; simp only [pW, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq]
    exact integrable_finset_sum_aux s fun i hi ↦ (hEP_int i hi).const_mul (w i)
  have h_pWE_eq_q : (fun ω ↦ pW ω * E ω) =ᵐ[μ] q := by
    filter_upwards [hac] with ω hω
    by_cases hq0 : q ω = 0
    · simp [E, hq0]
    · exact mul_div_cancel₀ _ (hω hq0)
  have hq_int : Integrable q μ := hEPW_int.congr h_pWE_eq_q
  have hq_int_one : ∫ ω, q ω ∂μ = 1 := by
    have h1 : ∫ _ : Ω, (1 : ℝ) ∂Q = 1 := by simp
    rw [hQ, integral_withDensity_ofReal_eq hq_m hq_nn] at h1
    simpa using h1
  have hEW_integral : ∫ ω, E ω ∂PW = 1 := by
    rw [integral_withDensity_ofReal_eq hpW_m hpW_nn, integral_congr_ae h_pWE_eq_q,
      hq_int_one]
  have hEW_sum : ∫ ω, E ω ∂PW = ∑ i ∈ s, w i * ∫ ω, E ω ∂(P i) := by
    rw [integral_withDensity_ofReal_eq hpW_m hpW_nn]
    have hsum_eq : (fun ω ↦ pW ω * E ω) = fun ω ↦ ∑ i ∈ s, w i * (p i ω * E ω) := by
      ext ω; simp only [pW, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq, integral_finset_sum_aux s fun i hi ↦ (hEP_int i hi).const_mul (w i)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_const_mul, hP_eq i hi,
      integral_withDensity_ofReal_eq (hp_m i hi) (hp_nn i hi)]
  have hcomp_one : ∀ i ∈ s, ∫ ω, E ω ∂(P i) = 1 := by
    have hle : ∀ i ∈ s, w i * ∫ ω, E ω ∂(P i) ≤ w i * 1 := fun i hi ↦
      mul_le_mul_of_nonneg_left (hE_evar (P i) (hP_mem i hi)).integral_le_one (hw_pos i hi).le
    have heq_sum : ∑ i ∈ s, w i * ∫ ω, E ω ∂(P i) = ∑ i ∈ s, w i * 1 := by
      rw [← hEW_sum, hEW_integral]; simp [hw_sum]
    have hall_eq := (Finset.sum_eq_sum_iff_of_le hle).mp heq_sum
    intro i hi
    exact mul_left_cancel₀ (hw_pos i hi).ne' (hall_eq i hi)
  have hPW_evar : ∀ E' : Ω → ℝ, (∀ P₀ ∈ ℋ₀, IsEVariable E' P₀) →
      Integrable E' PW ∧ ∫ ω, E' ω ∂PW ≤ 1 := by
    intro E' hE'
    have hE'P_int (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ p i ω * E' ω) μ :=
      (integrable_withDensity_ofReal_iff (hp_m i hi) (hp_nn i hi)).mp
        (hP_eq i hi ▸ (hE' (P i) (hP_mem i hi)).integrable)
    have hE'PW_int : Integrable (fun ω ↦ pW ω * E' ω) μ := by
      have hsum_eq : (fun ω ↦ pW ω * E' ω) = fun ω ↦ ∑ i ∈ s, w i * (p i ω * E' ω) := by
        ext ω; simp only [pW, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_eq]
      exact integrable_finset_sum_aux s fun i hi ↦ (hE'P_int i hi).const_mul (w i)
    refine ⟨(integrable_withDensity_ofReal_iff hpW_m hpW_nn).mpr hE'PW_int, ?_⟩
    rw [integral_withDensity_ofReal_eq hpW_m hpW_nn]
    have hsum_eq : (fun ω ↦ pW ω * E' ω) = fun ω ↦ ∑ i ∈ s, w i * (p i ω * E' ω) := by
      ext ω; simp only [pW, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq, integral_finset_sum_aux s fun i hi ↦ (hE'P_int i hi).const_mul (w i)]
    simp_rw [integral_const_mul]
    calc
      ∑ i ∈ s, w i * ∫ ω, p i ω * E' ω ∂μ
        = ∑ i ∈ s, w i * ∫ ω, E' ω ∂(P i) := Finset.sum_congr rfl fun i hi ↦ by
            rw [hP_eq i hi, integral_withDensity_ofReal_eq (hp_m i hi) (hp_nn i hi)]
      _ ≤ ∑ i ∈ s, w i * 1 := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (hE' (P i) (hP_mem i hi)).integral_le_one (hw_pos i hi).le
      _ = 1 := by simp [hw_sum]
  have hgap_nn_of : ∀ E' : Ω → ℝ, (∀ P₀ ∈ ℋ₀, IsEVariable E' P₀) → (∀ᵐ ω ∂Q, 0 < E' ω) →
      0 ≤ᵐ[PW] fun ω ↦ (E' ω - E ω) - E ω * Real.log (E' ω / E ω) := by
    intro E' hE' hE'_pos
    change ∀ᵐ ω ∂(μ.withDensity (fun ω ↦ ENNReal.ofReal (pW ω))),
      0 ≤ (E' ω - E ω) - E ω * Real.log (E' ω / E ω)
    rw [ae_withDensity_iff hpW_m.ennreal_ofReal]
    have hE'_nn_on : ∀ i ∈ s, ∀ᵐ ω ∂μ, p i ω ≠ 0 → 0 ≤ E' ω := fun i hi ↦ by
      have h1 : ∀ᵐ ω ∂(μ.withDensity (fun ω ↦ ENNReal.ofReal (p i ω))), 0 ≤ E' ω :=
        hP_eq i hi ▸ (hE' (P i) (hP_mem i hi)).ae_nonneg
      rw [ae_withDensity_iff (hp_m i hi).ennreal_ofReal] at h1
      filter_upwards [h1, hp_nn i hi] with ω hω hpω hpne
      exact hω fun h0 ↦ hpne (le_antisymm (ENNReal.ofReal_eq_zero.mp h0) hpω)
    have hall_i : ∀ᵐ ω ∂μ, ∀ i ∈ s, p i ω ≠ 0 → 0 ≤ E' ω := by
      rw [eventually_all_finset]; exact hE'_nn_on
    have hE'_pos_Q : ∀ᵐ ω ∂μ, ENNReal.ofReal (q ω) ≠ 0 → 0 < E' ω := by
      have h1 := hE'_pos
      rwa [hQ, ae_withDensity_iff hq_m.ennreal_ofReal] at h1
    filter_upwards [hq_nn, hac, hpW_nn, hall_i, hE'_pos_Q] with ω hqω hacω hpWω hallω hE'posQ hpWne
    by_cases hq0 : q ω = 0
    · have hE0 : E ω = 0 := by simp [E, hq0]
      simp only [hE0, sub_zero, zero_mul]
      have hex : ∃ i ∈ s, p i ω ≠ 0 := by
        by_contra! hall
        have : pW ω = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hall i hi]
        exact hpWne (by simp [this])
      obtain ⟨i, hi, hipne⟩ := hex
      exact hallω i hi hipne
    · have hqpos : 0 < q ω := lt_of_le_of_ne hqω (Ne.symm hq0)
      have hpWpos : 0 < pW ω := lt_of_le_of_ne hpWω (Ne.symm (hacω hq0))
      have hEpos : 0 < E ω := div_pos hqpos hpWpos
      have hqne : ENNReal.ofReal (q ω) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]; exact not_le.mpr hqpos
      have hE'pos : 0 < E' ω := hE'posQ hqne
      have hlog : Real.log (E' ω / E ω) ≤ E' ω / E ω - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hE'pos hEpos)
      have hmul : E ω * Real.log (E' ω / E ω) ≤ E' ω - E ω := by
        calc
          E ω * Real.log (E' ω / E ω) ≤ E ω * (E' ω / E ω - 1) :=
            mul_le_mul_of_nonneg_left hlog hEpos.le
          _ = E' ω - E ω := by field_simp [hEpos.ne']
      linarith
  have h_int_diff_of : ∀ E' : Ω → ℝ, (∀ᵐ ω ∂Q, 0 < E' ω) →
      Integrable (fun ω ↦ Real.log (E' ω)) Q →
      Integrable (fun ω ↦ E ω * Real.log (E' ω / E ω)) PW ∧
        ∫ ω, (Real.log (E' ω) - Real.log (E ω)) ∂Q =
          ∫ ω, E ω * Real.log (E' ω / E ω) ∂PW := by
    intro E' hE'_pos hint_log'
    have h_eq : (fun ω ↦ pW ω * (E ω * Real.log (E' ω / E ω))) =ᵐ[μ]
        fun ω ↦ q ω * (Real.log (E' ω) - Real.log (E ω)) := by
      have h1 := hE'_pos
      rw [hQ, ae_withDensity_iff hq_m.ennreal_ofReal] at h1
      have h2 := hE_pos
      rw [hQ, ae_withDensity_iff hq_m.ennreal_ofReal] at h2
      filter_upwards [h_pWE_eq_q, hq_nn, h1, h2] with ω hpwe hqω hE'ω hEω
      by_cases hq0 : q ω = 0
      · rw [← mul_assoc, hpwe, hq0, zero_mul, zero_mul]
      · have hqpos : 0 < q ω := lt_of_le_of_ne hqω (Ne.symm hq0)
        have hqne : ENNReal.ofReal (q ω) ≠ 0 := by
          rw [ne_eq, ENNReal.ofReal_eq_zero]; exact not_le.mpr hqpos
        calc
          pW ω * (E ω * Real.log (E' ω / E ω))
            = (pW ω * E ω) * Real.log (E' ω / E ω) := by ring
          _ = q ω * (Real.log (E' ω) - Real.log (E ω)) := by
              rw [hpwe, Real.log_div (hE'ω hqne).ne' (hEω hqne).ne']
    have hdiff_int : Integrable (fun ω ↦ E ω * Real.log (E' ω / E ω)) PW := by
      rw [integrable_withDensity_ofReal_iff hpW_m hpW_nn]
      exact ((integrable_withDensity_ofReal_iff hq_m hq_nn).mp
        (hQ ▸ hint_log'.sub hint_log)).congr h_eq.symm
    refine ⟨hdiff_int, ?_⟩
    rw [hQ, integral_withDensity_ofReal_eq hq_m hq_nn,
      integral_withDensity_ofReal_eq hpW_m hpW_nn]
    exact integral_congr_ae h_eq.symm
  have hEPW_int' : Integrable E PW :=
    (integrable_withDensity_ofReal_iff hpW_m hpW_nn).mpr hEPW_int
  have hgro : IsGROEVariable E ℋ₀ Q := by
    refine ⟨hE_evar, hE_pos, hint_log, fun E' hE' hE'_pos hint_log' ↦ ?_⟩
    obtain ⟨hE'PW_int, hE'PW_le⟩ := hPW_evar E' hE'
    obtain ⟨hdiff_int, h_int_diff⟩ := h_int_diff_of E' hE'_pos hint_log'
    have hpointwise : (fun ω ↦ E ω * Real.log (E' ω / E ω)) ≤ᵐ[PW] fun ω ↦ E' ω - E ω := by
      filter_upwards [hgap_nn_of E' hE' hE'_pos] with ω hω using sub_nonneg.mp hω
    have hle_zero : ∫ ω, (Real.log (E' ω) - Real.log (E ω)) ∂Q ≤ 0 := by
      rw [h_int_diff]
      calc
        ∫ ω, E ω * Real.log (E' ω / E ω) ∂PW
          ≤ ∫ ω, (E' ω - E ω) ∂PW := integral_mono_ae hdiff_int (hE'PW_int.sub hEPW_int') hpointwise
        _ = ∫ ω, E' ω ∂PW - ∫ ω, E ω ∂PW := integral_sub hE'PW_int hEPW_int'
        _ ≤ 1 - 1 := by linarith [hE'PW_le, hEW_integral]
        _ = 0 := sub_self 1
    rw [integral_sub hint_log' hint_log] at hle_zero
    linarith
  refine ⟨hcomp_one, hgro, fun E' hE' hE'_pos hint_log' heq ↦ ?_⟩
  obtain ⟨hE'PW_int, hE'PW_le⟩ := hPW_evar E' hE'
  obtain ⟨hdiff_int, h_int_diff⟩ := h_int_diff_of E' hE'_pos hint_log'
  have hgap_nn := hgap_nn_of E' hE' hE'_pos
  have h_log_zero : ∫ ω, E ω * Real.log (E' ω / E ω) ∂PW = 0 := by
    rw [← h_int_diff, integral_sub hint_log' hint_log, heq, sub_self]
  have hgap_nonpos : ∫ ω, ((E' ω - E ω) - E ω * Real.log (E' ω / E ω)) ∂PW ≤ 0 := by
    have h1 := integral_sub (f := fun ω ↦ E' ω - E ω)
      (g := fun ω ↦ E ω * Real.log (E' ω / E ω)) (hE'PW_int.sub hEPW_int') hdiff_int
    have h2 := integral_sub hE'PW_int hEPW_int'
    linarith [hE'PW_le, hEW_integral]
  have hgap_zero : (fun ω ↦ (E' ω - E ω) - E ω * Real.log (E' ω / E ω)) =ᵐ[PW] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hgap_nn ((hE'PW_int.sub hEPW_int').sub hdiff_int)).mp
      (le_antisymm hgap_nonpos (integral_nonneg_of_ae hgap_nn))
  have hgap_Q : ∀ᵐ ω ∂Q, (E' ω - E ω) - E ω * Real.log (E' ω / E ω) = 0 := by
    have h1 : ∀ᵐ ω ∂(μ.withDensity (fun ω ↦ ENNReal.ofReal (pW ω))),
        (E' ω - E ω) - E ω * Real.log (E' ω / E ω) = 0 := hgap_zero
    rw [ae_withDensity_iff hpW_m.ennreal_ofReal] at h1
    rw [hQ, ae_withDensity_iff hq_m.ennreal_ofReal]
    filter_upwards [h1, hq_nn, hac, hpW_nn] with ω hω hqω hacω hpWω hqne
    have hq0 : q ω ≠ 0 := fun h0 ↦ hqne (by simp [h0])
    have hpWpos : 0 < pW ω := lt_of_le_of_ne hpWω (Ne.symm (hacω hq0))
    exact hω (by rw [ne_eq, ENNReal.ofReal_eq_zero]; exact not_le.mpr hpWpos)
  filter_upwards [hgap_Q, hE_pos, hE'_pos] with ω hω hEpos hE'pos
  have hlog_eq : Real.log (E' ω / E ω) = E' ω / E ω - 1 := by
    have : E ω * Real.log (E' ω / E ω) = E ω * (E' ω / E ω - 1) := by
      calc
        E ω * Real.log (E' ω / E ω) = E' ω - E ω := by linarith
        _ = E ω * (E' ω / E ω - 1) := by field_simp [hEpos.ne']
    exact mul_left_cancel₀ hEpos.ne' this
  have hratio_one : E' ω / E ω = 1 := by
    by_contra hne
    have hstrict := Real.log_lt_sub_one_of_pos (div_pos hE'pos hEpos) hne
    linarith
  exact (div_eq_one_iff_eq hEpos.ne').mp hratio_one

/-- Single-distribution special case of `isGROEVariable_of_likelihoodRatio_finset`: if
`P₀ ∈ ℋ₀` has density `p₀` and `E = q / p₀` is an e-variable across `ℋ₀` with `Q ≪ P₀` and
`Q`-integrable logarithm, then `E` is `Q`-GRO across `ℋ₀`. -/
theorem isGROEVariable_of_likelihoodRatio {μ : Measure Ω}
    {ℋ₀ : Set (Measure Ω)} {Q P₀ : Measure Ω} [IsProbabilityMeasure Q]
    {q p₀ : Ω → ℝ} (hP₀_mem : P₀ ∈ ℋ₀)
    (hq_m : Measurable q) (hq_nn : 0 ≤ᵐ[μ] q)
    (hQ : Q = μ.withDensity (fun ω ↦ ENNReal.ofReal (q ω)))
    (hp₀_m : Measurable p₀) (hp₀_nn : 0 ≤ᵐ[μ] p₀)
    (hP₀ : P₀ = μ.withDensity (fun ω ↦ ENNReal.ofReal (p₀ ω)))
    (hE_evar : ∀ P ∈ ℋ₀, IsEVariable (fun ω ↦ q ω / p₀ ω) P)
    (hac : ∀ᵐ ω ∂μ, q ω ≠ 0 → p₀ ω ≠ 0)
    (hint_log : Integrable (fun ω ↦ Real.log (q ω / p₀ ω)) Q) :
    IsGROEVariable (fun ω ↦ q ω / p₀ ω) ℋ₀ Q := by
  have hres := isGROEVariable_of_likelihoodRatio_finset (ι := Unit) (s := {()})
    (w := fun _ ↦ 1) (P := fun _ ↦ P₀) (p := fun _ ↦ p₀)
    hq_m hq_nn hQ (fun _ _ ↦ zero_lt_one) (by simp)
    (fun _ _ ↦ hP₀_mem) (fun _ _ ↦ hp₀_m) (fun _ _ ↦ hp₀_nn) (fun _ _ ↦ hP₀)
    (by simpa using hE_evar) (by simpa using hac) (by simpa using hint_log)
  simpa using hres.2.1

/-- **Variational Reverse Information Projection (RIPr) E-Variable Criterion**: if `ℋ₀` is a convex
class of probability densities with respect to `μ` and `p₀ ∈ ℋ₀` minimizes the relative entropy
`∫ ω, q ω * Real.log (q ω / p ω) ∂μ` over `p ∈ ℋ₀` (with `q ω ≠ 0 → 0 < p₀ ω`), then `q / p₀` is
an e-variable under every `p ∈ ℋ₀` for which `(q / p₀) * p` is `μ`-integrable. -/
theorem isEVariable_of_ripr_minimizer {μ : Measure Ω}
    {ℋ₀ : Set (Ω → ℝ)} (hconv : Convex ℝ ℋ₀)
    (hmem_dens : ∀ p ∈ ℋ₀, Measurable p ∧ (∀ ω, 0 ≤ p ω) ∧ ∫ ω, p ω ∂μ = 1)
    {q p₀ : Ω → ℝ} (hq_m : Measurable q) (hq_nn : ∀ ω, 0 ≤ q ω)
    (hq_int : Integrable q μ) (hq_one : ∫ ω, q ω ∂μ = 1)
    (hp₀_mem : p₀ ∈ ℋ₀) (hp₀_pos : ∀ ω, q ω ≠ 0 → 0 < p₀ ω)
    (hkl₀_int : Integrable (fun ω ↦ q ω * Real.log (q ω / p₀ ω)) μ)
    (hmin : ∀ p ∈ ℋ₀, Integrable (fun ω ↦ q ω * Real.log (q ω / p ω)) μ →
      ∫ ω, q ω * Real.log (q ω / p₀ ω) ∂μ ≤ ∫ ω, q ω * Real.log (q ω / p ω) ∂μ)
    {p : Ω → ℝ} (hp_mem : p ∈ ℋ₀)
    (hp_prod_int : Integrable (fun ω ↦ (q ω / p₀ ω) * p ω) μ) :
    IsEVariable (fun ω ↦ q ω / p₀ ω) (μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω))) := by
  obtain ⟨hp_m, hp_nn, _⟩ := hmem_dens p hp_mem
  obtain ⟨hp₀_m, hp₀_nn, _⟩ := hmem_dens p₀ hp₀_mem
  have hE_nn : ∀ ω, 0 ≤ q ω / p₀ ω := fun ω ↦ div_nonneg (hq_nn ω) (hp₀_nn ω)
  have hpE_eq : (fun ω ↦ p ω * (q ω / p₀ ω)) = fun ω ↦ (q ω / p₀ ω) * p ω := by
    ext ω; ring
  have hE_int : Integrable (fun ω ↦ q ω / p₀ ω)
      (μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω))) :=
    (integrable_withDensity_ofReal_iff hp_m (Eventually.of_forall hp_nn)).mpr
      (hpE_eq ▸ hp_prod_int)
  refine ⟨hE_int, Eventually.of_forall hE_nn, ?_⟩
  rw [integral_withDensity_ofReal_eq hp_m (Eventually.of_forall hp_nn), hpE_eq]
  let t : ℕ → ℝ := fun k ↦ 1 / (k + 3 : ℝ)
  have ht_pos (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have ht_lt_half (k : ℕ) : t k < 1 / 2 := by
    dsimp [t]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let r : Ω → ℝ := fun ω ↦ p ω / p₀ ω
  let g : ℕ → Ω → ℝ := fun k ω ↦ q ω * (Real.log (1 + t k * (r ω - 1)) / t k)
  have hg_m (k : ℕ) : Measurable (g k) :=
    hq_m.mul (((measurable_const.add
      ((hp_m.div hp₀_m).sub measurable_const |>.const_mul (t k))).log).div_const _)
  have hdom_int : Integrable (fun ω ↦ q ω * (r ω + 2)) μ := by
    have h_eq : (fun ω ↦ q ω * (r ω + 2)) = fun ω ↦ (q ω / p₀ ω) * p ω + 2 * q ω := by
      ext ω; simp only [r]; ring
    rw [h_eq]; exact hp_prod_int.add (hq_int.const_mul 2)
  have hg_bound (k : ℕ) (ω : Ω) : ‖g k ω‖ ≤ q ω * (r ω + 2) := by
    rw [Real.norm_eq_abs]
    by_cases hq0 : q ω = 0
    · simp [g, hq0]
    · have hqpos : 0 < q ω := lt_of_le_of_ne (hq_nn ω) (Ne.symm hq0)
      have hp₀pos : 0 < p₀ ω := hp₀_pos ω hq0
      have hr_nn : 0 ≤ r ω := div_nonneg (hp_nn ω) hp₀pos.le
      have hu_ge : -(1 / 2 : ℝ) ≤ t k * (r ω - 1) := by
        nlinarith [ht_pos k, ht_lt_half k]
      have harg_pos : 0 < 1 + t k * (r ω - 1) := by linarith
      have hlog_upper : Real.log (1 + t k * (r ω - 1)) ≤ t k * r ω := by
        calc
          Real.log (1 + t k * (r ω - 1)) ≤ t k * (r ω - 1) :=
            Real.log_le_sub_one_of_pos harg_pos |>.trans_eq (by ring)
          _ ≤ t k * r ω := by nlinarith [ht_pos k]
      have hlog_lower : -(2 * t k) ≤ Real.log (1 + t k * (r ω - 1)) := by
        have hinv_pos : 0 < (1 + t k * (r ω - 1))⁻¹ := inv_pos.mpr harg_pos
        have h1 : Real.log ((1 + t k * (r ω - 1))⁻¹) ≤ (1 + t k * (r ω - 1))⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos hinv_pos
        rw [Real.log_inv] at h1
        have h2 : (1 + t k * (r ω - 1))⁻¹ - 1 ≤ 2 * t k := by
          have hden : (1 / 2 : ℝ) ≤ 1 + t k * (r ω - 1) := by linarith
          have hnum : -(t k * (r ω - 1)) ≤ t k := by nlinarith [ht_pos k]
          have heq : (1 + t k * (r ω - 1))⁻¹ - 1 =
              -(t k * (r ω - 1)) / (1 + t k * (r ω - 1)) := by
            field_simp [harg_pos.ne']; ring
          rw [heq]
          calc
            -(t k * (r ω - 1)) / (1 + t k * (r ω - 1))
              ≤ t k / (1 + t k * (r ω - 1)) := div_le_div_of_nonneg_right hnum (by linarith)
            _ ≤ t k / (1 / 2) := div_le_div_of_nonneg_left (ht_pos k).le (by norm_num) hden
            _ = 2 * t k := by ring
        linarith
      have habs_div : |Real.log (1 + t k * (r ω - 1)) / t k| ≤ r ω + 2 := by
        rw [abs_div, abs_of_pos (ht_pos k), div_le_iff₀ (ht_pos k), abs_le]
        constructor <;> nlinarith [ht_pos k, hr_nn]
      calc
        |q ω * (Real.log (1 + t k * (r ω - 1)) / t k)|
          = q ω * |Real.log (1 + t k * (r ω - 1)) / t k| := by
              rw [abs_mul, abs_of_pos hqpos]
        _ ≤ q ω * (r ω + 2) := mul_le_mul_of_nonneg_left habs_div hqpos.le
  have hg_int (k : ℕ) : Integrable (g k) μ :=
    hdom_int.mono' (hg_m k).aestronglyMeasurable (Eventually.of_forall (hg_bound k))
  have hg_nonpos (k : ℕ) : ∫ ω, g k ω ∂μ ≤ 0 := by
    let pt : Ω → ℝ := (1 - t k) • p₀ + t k • p
    have hpt_mem : pt ∈ ℋ₀ :=
      hconv hp₀_mem hp_mem (by linarith [ht_lt_half k]) (ht_pos k).le (by ring)
    have hpt_decomp : ∀ ω, q ω ≠ 0 →
        q ω * Real.log (q ω / pt ω) = q ω * Real.log (q ω / p₀ ω) - t k * g k ω := by
      intro ω hq0
      have hqpos : 0 < q ω := lt_of_le_of_ne (hq_nn ω) (Ne.symm hq0)
      have hp₀pos : 0 < p₀ ω := hp₀_pos ω hq0
      have hpt_eq : pt ω = p₀ ω * (1 + t k * (r ω - 1)) := by
        simp only [pt, r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hp₀pos.ne']; ring
      have harg_pos : 0 < 1 + t k * (r ω - 1) := by
        nlinarith [ht_pos k, ht_lt_half k, div_nonneg (hp_nn ω) hp₀pos.le]
      rw [hpt_eq, ← div_div, Real.log_div (div_pos hqpos hp₀pos).ne' harg_pos.ne']
      dsimp [g]; field_simp [(ht_pos k).ne']
    have hkl_pt_eq : (fun ω ↦ q ω * Real.log (q ω / pt ω)) =
        fun ω ↦ q ω * Real.log (q ω / p₀ ω) - t k * g k ω := by
      ext ω; by_cases hq0 : q ω = 0
      · simp [g, hq0]
      · exact hpt_decomp ω hq0
    have hkl_pt_int : Integrable (fun ω ↦ q ω * Real.log (q ω / pt ω)) μ := by
      rw [hkl_pt_eq]; exact hkl₀_int.sub ((hg_int k).const_mul (t k))
    have hle := hmin pt hpt_mem hkl_pt_int
    rw [hkl_pt_eq, integral_sub hkl₀_int ((hg_int k).const_mul (t k)), integral_const_mul] at hle
    have hmul_nonpos : t k * ∫ ω, g k ω ∂μ ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hmul_nonpos (ht_pos k)
  have ht_tendsto : Tendsto t atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 / (((k + 2 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
    refine h1.congr fun k ↦ ?_
    simp only [t, Nat.cast_add, Nat.cast_ofNat]
    ring_nf
  have hg_lim (ω : Ω) : Tendsto (fun k ↦ g k ω) atTop (𝓝 (q ω * (r ω - 1))) := by
    have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x * (r ω - 1))) (r ω - 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (r ω - 1) |>.const_add 1).log
        (by norm_num)
    have hsl := hderiv.tendsto_slope_zero
    simp only [zero_add, smul_eq_mul] at hsl
    have ht_nhds : Tendsto t atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_tendsto, Eventually.of_forall fun k ↦ (ht_pos k).ne'⟩
    have hsl' : Tendsto (fun k ↦ Real.log (1 + t k * (r ω - 1)) / t k) atTop (𝓝 (r ω - 1)) := by
      refine (hsl.comp ht_nhds).congr fun k ↦ ?_
      simp [div_eq_inv_mul]
    exact hsl'.const_mul (q ω)
  have hlim_int : Integrable (fun ω ↦ q ω * (r ω - 1)) μ := by
    have h_eq : (fun ω ↦ q ω * (r ω - 1)) = fun ω ↦ (q ω / p₀ ω) * p ω - q ω := by
      ext ω; simp only [r]; ring
    rw [h_eq]; exact hp_prod_int.sub hq_int
  have hlim_nonpos : ∫ ω, q ω * (r ω - 1) ∂μ ≤ 0 :=
    le_of_tendsto (tendsto_integral_filter_of_dominated_convergence
      (F := g) (f := fun ω ↦ q ω * (r ω - 1)) (bound := fun ω ↦ q ω * (r ω + 2))
      (Eventually.of_forall fun k ↦ (hg_m k).aestronglyMeasurable)
      (Eventually.of_forall fun k ↦ Eventually.of_forall (hg_bound k)) hdom_int
      (Eventually.of_forall hg_lim)) (Eventually.of_forall hg_nonpos)
  have h_split : ∫ ω, q ω * (r ω - 1) ∂μ = ∫ ω, (q ω / p₀ ω) * p ω ∂μ - 1 := by
    have h_eq : (fun ω ↦ q ω * (r ω - 1)) = fun ω ↦ (q ω / p₀ ω) * p ω - q ω := by
      ext ω; simp only [r]; ring
    rw [h_eq, integral_sub hp_prod_int hq_int, hq_one]
  linarith

private lemma measurePreserving_pi_tail (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) :
    MeasurePreserving (fun x : Fin (k + 1) → Ω ↦ fun j : Fin k ↦ x j.succ)
      (Measure.pi (fun _ : Fin (k + 1) ↦ P)) (Measure.pi (fun _ : Fin k ↦ P)) := by
  have hm : Measurable (fun x : Fin (k + 1) → Ω ↦ fun j : Fin k ↦ x j.succ) :=
    Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply j.succ
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : ((fun x : Fin (k + 1) → Ω ↦ fun j : Fin k ↦ x j.succ) ⁻¹' Set.univ.pi s) =
      Set.univ.pi (Fin.cons Set.univ s) := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun hx i ↦ Fin.cases trivial hx i, fun hx j ↦ hx j.succ⟩
  rw [hpre, Measure.pi_pi, Fin.prod_univ_succ]
  simp

private lemma isEVariable_pi_aux {E : Ω → ℝ} (hE_m : Measurable E)
    {P : Measure Ω} [IsProbabilityMeasure P] (hE : IsEVariable E P) (m : ℕ) :
    IsEVariable (fun x : Fin m → Ω ↦ ∏ j : Fin m, E (x j)) (Measure.pi (fun _ : Fin m ↦ P)) := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact isEVariable_one _
  | succ k ih =>
    have h_split : (fun x : Fin (k + 1) → Ω ↦ ∏ j : Fin (k + 1), E (x j)) =
        (fun x : Fin (k + 1) → Ω ↦ E (x 0)) *
          (fun x : Fin (k + 1) → Ω ↦ ∏ j : Fin k, E (x j.succ)) := by
      ext x; simp [Fin.prod_univ_succ]
    rw [h_split]
    have hcoord0 : IsEVariable (fun x : Fin (k + 1) → Ω ↦ E (x 0))
        (Measure.pi (fun _ : Fin (k + 1) ↦ P)) := by
      have hmp := measurePreserving_eval (fun _ : Fin (k + 1) ↦ P) 0
      refine ⟨hmp.integrable_comp_of_integrable hE.integrable, ?_, ?_⟩
      · exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (k + 1) ↦ P) (i := 0)).eventually
          hE.ae_nonneg
      · have hint_eq : ∫ x : Fin (k + 1) → Ω, E (x 0) ∂Measure.pi (fun _ : Fin (k + 1) ↦ P) =
            ∫ ω, E ω ∂P := by
          conv_rhs => rw [← hmp.map_eq]
          exact (integral_map (μ := Measure.pi (fun _ : Fin (k + 1) ↦ P))
            (φ := fun x : Fin (k + 1) → Ω ↦ x 0) (f := E)
            (measurable_pi_apply 0).aemeasurable
            (hmp.map_eq.symm ▸ hE.integrable.aestronglyMeasurable)).symm
        exact hint_eq ▸ hE.integral_le_one
    have htail : IsEVariable (fun x : Fin (k + 1) → Ω ↦ ∏ j : Fin k, E (x j.succ))
        (Measure.pi (fun _ : Fin (k + 1) ↦ P)) := by
      have hmp := measurePreserving_pi_tail P k
      have hprod_m : Measurable (fun x : Fin k → Ω ↦ ∏ j : Fin k, E (x j)) :=
        Finset.measurable_fun_prod _ fun j _ ↦ hE_m.comp (measurable_pi_apply j)
      refine ⟨hmp.integrable_comp_of_integrable ih.integrable, ?_, ?_⟩
      · have hae : ∀ᵐ y ∂(Measure.pi (fun _ : Fin (k + 1) ↦ P)).map
            (fun x : Fin (k + 1) → Ω ↦ fun j : Fin k ↦ x j.succ), 0 ≤ ∏ j : Fin k, E (y j) := by
          rw [hmp.map_eq]; exact ih.ae_nonneg
        rw [ae_map_iff hmp.measurable.aemeasurable
          (measurableSet_le measurable_const hprod_m)] at hae
        exact hae
      · have hint_eq : ∫ x : Fin (k + 1) → Ω, (∏ j : Fin k, E (x j.succ))
            ∂Measure.pi (fun _ : Fin (k + 1) ↦ P) =
            ∫ y : Fin k → Ω, (∏ j : Fin k, E (y j)) ∂Measure.pi (fun _ : Fin k ↦ P) := by
          rw [← hmp.map_eq]
          exact (integral_map (μ := Measure.pi (fun _ : Fin (k + 1) ↦ P))
            (φ := fun x : Fin (k + 1) → Ω ↦ fun j : Fin k ↦ x j.succ)
            (f := fun y : Fin k → Ω ↦ ∏ j : Fin k, E (y j))
            hmp.measurable.aemeasurable
            (hmp.map_eq.symm ▸ ih.integrable.aestronglyMeasurable)).symm
        exact hint_eq ▸ ih.integral_le_one
    have hind : (fun x : Fin (k + 1) → Ω ↦ E (x 0)) ⟂ᵢ[Measure.pi (fun _ : Fin (k + 1) ↦ P)]
        (fun x : Fin (k + 1) → Ω ↦ ∏ j : Fin k, E (x j.succ)) := by
      have h_all : iIndepFun (fun (j : Fin (k + 1)) (x : Fin (k + 1) → Ω) ↦ E (x j))
          (Measure.pi (fun _ : Fin (k + 1) ↦ P)) :=
        iIndepFun_pi (μ := fun _ : Fin (k + 1) ↦ P) (X := fun _ ↦ E) fun _ ↦ hE_m.aemeasurable
      have h2 := ProbabilityTheory.iIndepFun.indepFun_finsetProd_of_notMem h_all
        (fun j ↦ hE_m.comp (measurable_pi_apply j)) (s := Finset.univ.image Fin.succ)
        (i := 0) (by simp)
      have hprod_eq : (∏ j ∈ Finset.univ.image (Fin.succ : Fin k → Fin (k + 1)),
          fun x : Fin (k + 1) → Ω ↦ E (x j)) =
          fun x : Fin (k + 1) → Ω ↦ ∏ j : Fin k, E (x j.succ) := by
        ext x
        rw [Finset.prod_apply, Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective k h)]
      rw [← hprod_eq]
      exact h2.symm
    exact hcoord0.mul_of_indepFun hind htail

private lemma pi_withDensity_ofReal_eq {μ : Measure Ω} [SigmaFinite μ] {f : Ω → ℝ}
    (hf_m : Measurable f) (hf_nn : 0 ≤ᵐ[μ] f) (m : ℕ) :
    Measure.pi (fun _ : Fin m ↦ μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω))) =
      (Measure.pi (fun _ : Fin m ↦ μ)).withDensity
        (fun x : Fin m → Ω ↦ ENNReal.ofReal (∏ j : Fin m, f (x j))) := by
  have hprod_ofReal : ∀ᵐ x ∂Measure.pi (fun _ : Fin m ↦ μ),
      ENNReal.ofReal (∏ j : Fin m, f (x j)) = ∏ j : Fin m, ENNReal.ofReal (f (x j)) := by
    have hall : ∀ j : Fin m, ∀ᵐ x ∂Measure.pi (fun _ : Fin m ↦ μ), 0 ≤ f (x j) := fun j ↦
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m ↦ μ) (i := j)).eventually hf_nn
    rw [← eventually_all] at hall
    filter_upwards [hall] with x hx
    exact ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hx j
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    lintegral_congr_ae (ae_restrict_of_ae hprod_ofReal)]
  have hl : ∀ (n : ℕ) (t : Fin n → Set Ω), (∀ j, MeasurableSet (t j)) →
      ∫⁻ x in Set.univ.pi t, ∏ j : Fin n, ENNReal.ofReal (f (x j))
        ∂Measure.pi (fun _ : Fin n ↦ μ) =
      ∏ j : Fin n, ∫⁻ ω in t j, ENNReal.ofReal (f ω) ∂μ := by
    intro n
    induction n with
    | zero =>
      intro t _
      have huniv : Set.univ.pi t = Set.univ := by ext x; simp
      rw [huniv, Measure.restrict_univ]
      simp
    | succ k ih =>
      intro t ht
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Ω) 0
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0).symm
      have hpre : e.symm ⁻¹' Set.univ.pi t =
          (t 0) ×ˢ (Set.univ.pi (fun j : Fin k ↦ t j.succ)) := by
        ext ⟨a, y⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
        refine ⟨fun h ↦ ⟨?_, fun j ↦ ?_⟩, fun ⟨h0, hk⟩ i ↦ Fin.cases h0 hk i⟩
        · simpa [e] using h 0
        · simpa [e] using h j.succ
      have hf_prod_m : Measurable (fun x : Fin (k + 1) → Ω ↦
          ∏ j : Fin (k + 1), ENNReal.ofReal (f (x j))) :=
        Finset.measurable_fun_prod _ fun j _ ↦ hf_m.ennreal_ofReal.comp (measurable_pi_apply j)
      rw [← hmp.map_eq,
        setLIntegral_map (MeasurableSet.univ_pi ht) hf_prod_m e.symm.measurable,
        hpre, ← Measure.prod_restrict]
      have hprod_fn : (fun p : Ω × (Fin k → Ω) ↦
            ∏ j : Fin (k + 1), ENNReal.ofReal (f (e.symm p j))) =
          fun p : Ω × (Fin k → Ω) ↦
            ENNReal.ofReal (f p.1) * ∏ j : Fin k, ENNReal.ofReal (f (p.2 j)) := by
        ext ⟨a, y⟩
        rw [Fin.prod_univ_succ]
        simp [e, MeasurableEquiv.piFinSuccAbove]
      have hmeas_y : Measurable (fun y : Fin k → Ω ↦
          ∏ j : Fin k, ENNReal.ofReal (f (y j))) :=
        Finset.measurable_fun_prod _ fun j _ ↦ hf_m.ennreal_ofReal.comp (measurable_pi_apply j)
      have hmeas_prod : Measurable (fun p : Ω × (Fin k → Ω) ↦
          ENNReal.ofReal (f p.1) * ∏ j : Fin k, ENNReal.ofReal (f (p.2 j))) :=
        (hf_m.ennreal_ofReal.comp measurable_fst).mul (hmeas_y.comp measurable_snd)
      rw [hprod_fn, lintegral_prod _ hmeas_prod.aemeasurable]
      simp_rw [lintegral_const_mul _ hmeas_y]
      rw [lintegral_mul_const _ hf_m.ennreal_ofReal,
        ih (fun j : Fin k ↦ t j.succ) (fun j ↦ ht j.succ), Fin.prod_univ_succ]
  rw [hl m s hs]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [withDensity_apply _ (hs j)]

/-- **I.i.d. Product GRO Optimality**: if `q / p₀` is an e-variable across `ℋ₀` with `Q ≪ P₀` and
`Q`-integrable logarithm, then for every horizon `m : ℕ`, the coordinatewise product
`x ↦ ∏ j : Fin m, q (x j) / p₀ (x j)` is an e-variable across `{P^{⊗ m} | P ∈ ℋ₀}` and is
`Q^{⊗ m}`-GRO. -/
theorem isGROEVariable_pi {μ : Measure Ω} [SigmaFinite μ]
    {ℋ₀ : Set (Measure Ω)} (hℋ₀_prob : ∀ P ∈ ℋ₀, IsProbabilityMeasure P)
    {Q P₀ : Measure Ω} [IsProbabilityMeasure Q]
    {q p₀ : Ω → ℝ} (hP₀_mem : P₀ ∈ ℋ₀)
    (hq_m : Measurable q) (hq_nn : 0 ≤ᵐ[μ] q)
    (hQ : Q = μ.withDensity (fun ω ↦ ENNReal.ofReal (q ω)))
    (hp₀_m : Measurable p₀) (hp₀_nn : 0 ≤ᵐ[μ] p₀)
    (hP₀ : P₀ = μ.withDensity (fun ω ↦ ENNReal.ofReal (p₀ ω)))
    (hE_evar : ∀ P ∈ ℋ₀, IsEVariable (fun ω ↦ q ω / p₀ ω) P)
    (hac : ∀ᵐ ω ∂μ, q ω ≠ 0 → p₀ ω ≠ 0)
    (hint_log : Integrable (fun ω ↦ Real.log (q ω / p₀ ω)) Q) (m : ℕ) :
    let ℋ₀m : Set (Measure (Fin m → Ω)) := {Measure.pi (fun _ : Fin m ↦ P) | P ∈ ℋ₀}
    let Em : (Fin m → Ω) → ℝ := fun x ↦ ∏ j : Fin m, q (x j) / p₀ (x j)
    (∀ Pm ∈ ℋ₀m, IsEVariable Em Pm) ∧
      IsGROEVariable Em ℋ₀m (Measure.pi (fun _ : Fin m ↦ Q)) := by
  intro ℋ₀m Em
  let E : Ω → ℝ := fun ω ↦ q ω / p₀ ω
  have hE_m : Measurable E := hq_m.div hp₀_m
  have hpi_evar : ∀ Pm ∈ ℋ₀m, IsEVariable Em Pm := by
    rintro Pm ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hℋ₀_prob P hP
    exact isEVariable_pi_aux hE_m (hE_evar P hP) m
  have : IsProbabilityMeasure P₀ := hℋ₀_prob P₀ hP₀_mem
  have : IsProbabilityMeasure (μ.withDensity (fun ω ↦ ENNReal.ofReal (q ω))) := hQ ▸ inferInstance
  have : IsProbabilityMeasure (μ.withDensity (fun ω ↦ ENNReal.ofReal (p₀ ω))) :=
    hP₀ ▸ inferInstance
  let μm : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m ↦ μ)
  let qm : (Fin m → Ω) → ℝ := fun x ↦ ∏ j : Fin m, q (x j)
  let p₀m : (Fin m → Ω) → ℝ := fun x ↦ ∏ j : Fin m, p₀ (x j)
  have hqm_m : Measurable qm :=
    Finset.measurable_fun_prod _ fun j _ ↦ hq_m.comp (measurable_pi_apply j)
  have hp₀m_m : Measurable p₀m :=
    Finset.measurable_fun_prod _ fun j _ ↦ hp₀_m.comp (measurable_pi_apply j)
  have hqm_nn : 0 ≤ᵐ[μm] qm := by
    have hall : ∀ j : Fin m, ∀ᵐ x ∂μm, 0 ≤ q (x j) := fun j ↦ by
      dsimp only [μm]
      exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m ↦ μ) (i := j)).eventually hq_nn
    rw [← eventually_all] at hall
    filter_upwards [hall] with x hx using Finset.prod_nonneg fun j _ ↦ hx j
  have hp₀m_nn : 0 ≤ᵐ[μm] p₀m := by
    have hall : ∀ j : Fin m, ∀ᵐ x ∂μm, 0 ≤ p₀ (x j) := fun j ↦ by
      dsimp only [μm]
      exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m ↦ μ) (i := j)).eventually hp₀_nn
    rw [← eventually_all] at hall
    filter_upwards [hall] with x hx using Finset.prod_nonneg fun j _ ↦ hx j
  have hQm_eq : Measure.pi (fun _ : Fin m ↦ Q) =
      μm.withDensity (fun x ↦ ENNReal.ofReal (qm x)) := by
    rw [hQ]; exact pi_withDensity_ofReal_eq hq_m hq_nn m
  have hP₀m_eq : Measure.pi (fun _ : Fin m ↦ P₀) =
      μm.withDensity (fun x ↦ ENNReal.ofReal (p₀m x)) := by
    rw [hP₀]; exact pi_withDensity_ofReal_eq hp₀_m hp₀_nn m
  have hEm_eq : Em = fun x ↦ qm x / p₀m x := by
    ext x; simp [Em, qm, p₀m, Finset.prod_div_distrib]
  have hac_m : ∀ᵐ x ∂μm, qm x ≠ 0 → p₀m x ≠ 0 := by
    have hall : ∀ j : Fin m, ∀ᵐ x ∂μm, q (x j) ≠ 0 → p₀ (x j) ≠ 0 := fun j ↦ by
      dsimp only [μm]
      exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m ↦ μ) (i := j)).eventually hac
    rw [← eventually_all] at hall
    filter_upwards [hall] with x hx hqm0
    rw [Finset.prod_ne_zero_iff] at hqm0 ⊢
    intro j hj
    exact hx j (hqm0 j hj)
  have hint_log_m : Integrable (fun x ↦ Real.log (qm x / p₀m x))
      (Measure.pi (fun _ : Fin m ↦ Q)) := by
    have hEm_val : (fun x ↦ Real.log (qm x / p₀m x)) = fun x ↦ Real.log (Em x) := by
      ext x; rw [hEm_eq]
    rw [hEm_val]
    have hE_pos_Q : ∀ᵐ ω ∂Q, 0 < E ω := by
      have hQ_pos : ∀ᵐ ω ∂μ.withDensity (fun ω ↦ ENNReal.ofReal (q ω)), 0 < q ω := by
        rw [ae_withDensity_iff hq_m.ennreal_ofReal]
        filter_upwards [hq_nn] with ω hω hne
        exact lt_of_le_of_ne hω (Ne.symm fun h0 ↦ hne (by simp [h0]))
      have hac_Q : ∀ᵐ ω ∂μ.withDensity (fun ω ↦ ENNReal.ofReal (q ω)),
          q ω ≠ 0 → p₀ ω ≠ 0 := by
        rw [ae_withDensity_iff hq_m.ennreal_ofReal]
        filter_upwards [hac] with ω hω _ hq0 using hω hq0
      have hp₀_nn_Q : ∀ᵐ ω ∂μ.withDensity (fun ω ↦ ENNReal.ofReal (q ω)), 0 ≤ p₀ ω := by
        rw [ae_withDensity_iff hq_m.ennreal_ofReal]
        filter_upwards [hp₀_nn] with ω hω _ using hω
      rw [hQ]
      filter_upwards [hQ_pos, hac_Q, hp₀_nn_Q] with ω hqω hacω hp₀ω
      exact div_pos hqω (lt_of_le_of_ne hp₀ω (Ne.symm (hacω hqω.ne')))
    have hlog_prod : ∀ᵐ x ∂Measure.pi (fun _ : Fin m ↦ Q),
        Real.log (Em x) = ∑ j : Fin m, Real.log (E (x j)) := by
      have hall : ∀ j : Fin m, ∀ᵐ x ∂Measure.pi (fun _ : Fin m ↦ Q), 0 < E (x j) := fun j ↦
        (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m ↦ Q) (i := j)).eventually hE_pos_Q
      rw [← eventually_all] at hall
      filter_upwards [hall] with x hx
      exact Real.log_prod fun j _ ↦ (hx j).ne'
    have hsum_int : Integrable (fun x : Fin m → Ω ↦ ∑ j : Fin m, Real.log (E (x j)))
        (Measure.pi (fun _ : Fin m ↦ Q)) :=
      integrable_finset_sum_aux Finset.univ fun j _ ↦
        (measurePreserving_eval (fun _ : Fin m ↦ Q) j).integrable_comp_of_integrable hint_log
    exact hsum_int.congr (hlog_prod.mono fun _ h ↦ h.symm)
  refine ⟨hpi_evar, ?_⟩
  rw [hEm_eq]
  exact isGROEVariable_of_likelihoodRatio ⟨P₀, hP₀_mem, rfl⟩
    hqm_m hqm_nn hQm_eq hp₀m_m hp₀m_nn hP₀m_eq
    (by simpa [← hEm_eq] using hpi_evar) hac_m hint_log_m

/-- Nontrivial witness on `Bool`: with Bernoulli null `P₀ = Ber(1/4)` and alternative
`Q = Ber(3/4)`, the likelihood ratio `E(true) = 3`, `E(false) = 1/3` is a GRO e-variable for
`{P₀}` relative to `Q` with strictly positive expected logarithmic growth. -/
theorem exists_nontrivial_gro_eVariable_bool :
    Nontrivial Bool ∧
      ∃ (P₀ Q : Measure Bool) (E : Bool → ℝ),
        IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure Q ∧
          E true ≠ E false ∧ IsGROEVariable E {P₀} Q ∧
          0 < ∫ b, Real.log (E b) ∂Q := by
  refine ⟨inferInstance,
    bernoulliMeasure true false ⟨1 / 4, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩,
    bernoulliMeasure true false ⟨3 / 4, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩,
    fun b ↦ if b then 3 else (1 / 3 : ℝ),
    inferInstance, inferInstance, by norm_num, ?_⟩
  let P₀ := bernoulliMeasure true false ⟨1 / 4, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
  let Q := bernoulliMeasure true false ⟨3 / 4, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
  let p₀ : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
  let q : Bool → ℝ := fun b ↦ if b then 3 / 4 else 1 / 4
  let E : Bool → ℝ := fun b ↦ if b then 3 else 1 / 3
  have hP₀_dens : P₀ = (Measure.count : Measure Bool).withDensity
      (fun b ↦ ENNReal.ofReal (p₀ b)) := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    cases b
    · suffices (↑(unitInterval.toNNReal
          (unitInterval.symm ⟨1 / 4, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩)) : ℝ≥0∞) =
          ENNReal.ofReal (3 / 4) by
        simpa [P₀, p₀, bernoulliMeasure_def, withDensity_apply, lintegral_fintype]
      rw [← ENNReal.ofReal_coe_nnreal]; simp [unitInterval.coe_toNNReal]; norm_num
    · suffices (↑(unitInterval.toNNReal
          ⟨1 / 4, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩) : ℝ≥0∞) =
          ENNReal.ofReal (1 / 4) by
        simpa [P₀, p₀, bernoulliMeasure_def, withDensity_apply, lintegral_fintype]
      rw [← ENNReal.ofReal_coe_nnreal]; simp [unitInterval.coe_toNNReal]
  have hQ_dens : Q = (Measure.count : Measure Bool).withDensity
      (fun b ↦ ENNReal.ofReal (q b)) := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    cases b
    · suffices (↑(unitInterval.toNNReal
          (unitInterval.symm ⟨3 / 4, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩)) : ℝ≥0∞) =
          ENNReal.ofReal (1 / 4) by
        simpa [Q, q, bernoulliMeasure_def, withDensity_apply, lintegral_fintype]
      rw [← ENNReal.ofReal_coe_nnreal]
      simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]; norm_num
    · suffices (↑(unitInterval.toNNReal
          ⟨3 / 4, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩) : ℝ≥0∞) =
          ENNReal.ofReal (3 / 4) by
        simpa [Q, q, bernoulliMeasure_def, withDensity_apply, lintegral_fintype]
      rw [← ENNReal.ofReal_coe_nnreal]; simp [unitInterval.coe_toNNReal]
  have hE_eq : E = fun b ↦ q b / p₀ b := by
    ext b; cases b <;> norm_num [E, q, p₀]
  have hE_evar : ∀ P ∈ ({P₀} : Set (Measure Bool)), IsEVariable (fun b ↦ q b / p₀ b) P := by
    rintro P rfl
    refine ⟨integrable_bernoulliMeasure _ _ _ _, Eventually.of_forall fun b ↦ ?_, ?_⟩
    · cases b <;> norm_num [q, p₀]
    · rw [integral_bernoulliMeasure]; norm_num [q, p₀]
  have hgro := isGROEVariable_of_likelihoodRatio (μ := Measure.count) (ℋ₀ := {P₀})
    (Set.mem_singleton P₀) (Measurable.of_discrete)
    (Eventually.of_forall fun b ↦ by cases b <;> norm_num [q]) hQ_dens
    (Measurable.of_discrete)
    (Eventually.of_forall fun b ↦ by cases b <;> norm_num [p₀]) hP₀_dens
    hE_evar (Eventually.of_forall fun b _ ↦ by cases b <;> norm_num [p₀])
    (integrable_bernoulliMeasure _ _ _ _)
  rw [← hE_eq] at hgro
  refine ⟨hgro, ?_⟩
  rw [integral_bernoulliMeasure]
  simp only [↓reduceIte, Bool.false_eq_true, one_div, Real.log_inv, smul_eq_mul]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

end GRO

end ProbabilityTheory
