module

public import PaperLib.Probability.Filtering.ParticleModel

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Multinomial Feynman–Kac Particle $L^2$ Convergence and Uniform Mixing Error Bounds

Local sampling $L^2$ martingale variance, uniform-in-horizon $O(S^{-1})$ $L^2$ error bounds
under $m$-step mixing, and unconditional $L^2$ and in-probability laws of large numbers for
multinomial Feynman–Kac particle filters.

## Main declarations

- `ProbabilityTheory.feynmanKacParticleDiff`: centered single-particle martingale difference
  $h(\xi_i^{(j)}(\omega)) - \widehat{\eta}_i^S(\omega)(h)$.
- `ProbabilityTheory.integral_sq_feynmanKacParticleLocalError`: exact $L^2$ local-sampling
  variance identity $\mathbb{E}[((\eta_i^S - \widehat{\eta}_i^S)(h))^2] =
  S^{-1}\mathbb{E}[\widehat{\eta}_i^S((h - \widehat{\eta}_i^S(h))^2)] \le \mathrm{osc}(h)^2 / (4S)$.
- `ProbabilityTheory.integral_sq_measureEval_sub_feynmanKacFlow_le_uniform`: uniform $O(S^{-1})$
  $L^2$ error bound under `IsUniformMixing` and `HasUniformPotentialRatio`.
- `ProbabilityTheory.tendsto_integral_sq_measureEval_feynmanKacParticleEmpirical`,
  `ProbabilityTheory.tendsto_measureReal_abs_measureEval_feynmanKacParticleEmpirical_sub_ge`,
  `ProbabilityTheory.tendsto_integral_sq_measureEval_feynmanKacParticleWeighted`,
  `ProbabilityTheory.tendsto_measureReal_abs_measureEval_feynmanKacParticleWeighted_sub_ge`:
  unconditional $L^2$ and in-probability laws of large numbers under `IsRegularFeynmanKac`.
-/

@[expose] public section

open Filter MeasureTheory Preorder Set
open scoped ENNReal NNReal ProbabilityTheory BigOperators Topology

namespace ProbabilityTheory

section MartingaleMomentsAndLLN
variable {E : ℕ → Type*} [∀ t, MeasurableSpace (E t)]

/-- Single-particle centered martingale difference at generation $i$ and particle
$j \in \mathrm{Fin}\,S$ for a bounded measurable test function $h_i : E_i \to \mathbb{R}$:
$h_i(\xi_i^{(j)}(\omega)) - \widehat{\eta}_i^S(\omega)(h_i)$, where $\widehat{\eta}_0^S = \eta_0$
and $\widehat{\eta}_{k+1}^S(\omega) = \Phi_{k+1}(\eta_k^S(\omega))$. -/
noncomputable def feynmanKacParticleDiff (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (S i : ℕ) (j : Fin S) (h : E i → ℝ) (ω : FeynmanKacParticleSpace E S) : ℝ :=
  h (feynmanKacParticle E S i j ω) -
    measureEval (feynmanKacPredRef η₀ M G
      (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) h

/-- Definitional unfolding of `feynmanKacParticleDiff`. -/
lemma feynmanKacParticleDiff_def (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (S i : ℕ) (j : Fin S) (h : E i → ℝ) (ω : FeynmanKacParticleSpace E S) :
    feynmanKacParticleDiff η₀ M G S i j h ω =
      h (feynmanKacParticle E S i j ω) -
        measureEval (feynmanKacPredRef η₀ M G
          (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) h := by
  rfl

private lemma isBoundedMeasurable_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : β → ℝ} (hg : IsBoundedMeasurable g) {f : α → β} (hf : Measurable f) :
    IsBoundedMeasurable (fun x ↦ g (f x)) := by
  rcases hg with ⟨hgm, M, hM⟩
  exact ⟨hgm.comp hf, M, fun x ↦ hM (f x)⟩

private lemma measureEval_pos_of_pos_aux {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : IsBoundedMeasurable g) (hpos : ∀ x, 0 < g x) :
    0 < measureEval μ g := by
  rw [measureEval_apply]
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) hg.integrable_finite).mpr ?_
  rw [show Function.support g = Set.univ from Set.eq_univ_of_forall fun x ↦ (hpos x).ne',
    measure_univ]
  exact zero_lt_one

/-- Every deterministic flow measure $\eta_t$ is a probability measure under
`IsRegularFeynmanKac`. -/
lemma isProbabilityMeasure_feynmanKacFlow {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) :
    IsProbabilityMeasure (feynmanKacFlow η₀ M G t) := by
  have := hreg.1
  rw [feynmanKacFlow_eq_semigroup η₀ M G (Nat.zero_le t), feynmanKacFlow_zero]
  exact isProbabilityMeasure_feynmanKacSemigroup hreg (Nat.zero_le t) η₀

private alias isProbabilityMeasure_feynmanKacFlow_aux := isProbabilityMeasure_feynmanKacFlow

/-- Every empirical predictive reference measure $\widehat{\eta}_i^S(\omega)$ is a probability
measure when $1 \le S$. -/
lemma isProbabilityMeasure_feynmanKacPredRef_empirical {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) {S : ℕ} (hS : 1 ≤ S) (i : ℕ)
    (ω : FeynmanKacParticleSpace E S) :
    IsProbabilityMeasure
      (feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) := by
  have : ∀ s, IsProbabilityMeasure (feynmanKacParticleEmpirical E S s ω) :=
    fun s ↦ isProbabilityMeasure_feynmanKacParticleEmpirical hS s ω
  cases i with
  | zero => exact hreg.1
  | succ k =>
    rw [feynmanKacPredRef_succ, ← feynmanKacSemigroup_succ_self]
    exact isProbabilityMeasure_feynmanKacSemigroup hreg (Nat.le_succ k) _

private alias isProbabilityMeasure_predRef_empirical :=
  isProbabilityMeasure_feynmanKacPredRef_empirical

private lemma isBoundedMeasurable_sq {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : IsBoundedMeasurable f) : IsBoundedMeasurable (fun x ↦ f x ^ 2) := by
  rcases hf with ⟨hfm, B, hB⟩
  refine ⟨hfm.pow_const 2, B ^ 2, fun x ↦ ?_⟩
  rw [abs_of_nonneg (sq_nonneg (f x)), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2

private lemma isBoundedMeasurable_sub_const {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : IsBoundedMeasurable f) (c : ℝ) : IsBoundedMeasurable (fun x ↦ f x - c) := by
  rcases hf with ⟨hfm, B, hB⟩
  exact ⟨hfm.sub measurable_const, B + |c|, fun x ↦ (abs_sub _ _).trans (add_le_add (hB x) le_rfl)⟩

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hpt : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hpt]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For $i S \le m$, $\omega \mapsto \widehat{\eta}_i^S(\omega)(h)$ is
$\mathcal{F}_m^S$-measurable. -/
lemma measurable_measureEval_feynmanKacPredRef {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) {S : ℕ} (hS : 1 ≤ S) :
    ∀ (i : ℕ) {h : E i → ℝ}, IsBoundedMeasurable h →
      ∀ m, i * S ≤ m →
        Measurable[feynmanKacParticleFiltration E S m]
          (fun ω ↦ measureEval (feynmanKacPredRef η₀ M G
            (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) h)
  | 0, _, _, _, _ => by
      simp only [feynmanKacPredRef_zero]
      exact measurable_const
  | k + 1, h, hh, m, hm => by
      have := hreg.2.1 k
      have hGk := hreg.2.2.1 k
      have hMh := (isBoundedMeasurable_kernelMarkovOp (M k) hh).1
      have hpt : (fun ω ↦ measureEval (feynmanKacPredRef η₀ M G
            (fun s ↦ feynmanKacParticleEmpirical E S s ω) (k + 1)) h) =
          fun ω ↦ (∑ r : Fin S, G k (feynmanKacParticle E S k r ω) *
              kernelMarkovOp (M k) h (feynmanKacParticle E S k r ω)) /
            ∑ r : Fin S, G k (feynmanKacParticle E S k r ω) := by
        ext ω
        rw [feynmanKacPredRef_succ, feynmanKacStep_def, ← feynmanKacParticleWeighted_def]
        have := isProbabilityMeasure_feynmanKacParticleWeighted hreg hS k ω
        rw [measureEval_bind hh.integrable_finite,
          measureEval_feynmanKacParticleWeighted hreg hS k ω hMh]
      rw [hpt]
      have hnum : Measurable[feynmanKacParticleFiltration E S m]
          (fun ω ↦ ∑ r : Fin S, G k (feynmanKacParticle E S k r ω) *
            kernelMarkovOp (M k) h (feynmanKacParticle E S k r ω)) :=
        Finset.measurable_sum Finset.univ fun r _ ↦
          (hGk.1.comp (measurable_feynmanKacParticle_filtration hm r)).mul
            (hMh.comp (measurable_feynmanKacParticle_filtration hm r))
      have hden : Measurable[feynmanKacParticleFiltration E S m]
          (fun ω ↦ ∑ r : Fin S, G k (feynmanKacParticle E S k r ω)) :=
        Finset.measurable_sum Finset.univ fun r _ ↦
          hGk.1.comp (measurable_feynmanKacParticle_filtration hm r)
      exact hnum.div hden

private alias measurable_measureEval_predRef := measurable_measureEval_feynmanKacPredRef

private lemma probTvDist_le_one_aux {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : probTvDist μ ν ≤ 1 := by
  rw [probTvDist_le_iff_of_measure_univ_eq (by simp) zero_le_one]
  intro A _
  rw [abs_le]
  exact ⟨by linarith [measureReal_nonneg (μ := μ) (s := A), measureReal_le_one (μ := ν) (s := A)],
    by linarith [measureReal_le_one (μ := μ) (s := A), measureReal_nonneg (μ := ν) (s := A)]⟩

/-- Pointwise oscillation bound $|h(\xi_i^{(j)}(\omega)) - \widehat{\eta}_i^S(\omega)(h)| \le
\mathrm{osc}(h)$. -/
lemma abs_feynmanKacParticleDiff_le_osc {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (S i : ℕ) (j : Fin S)
    {h : E i → ℝ} (hh : IsBoundedMeasurable h) (ω : FeynmanKacParticleSpace E S) :
    |feynmanKacParticleDiff η₀ M G S i j h ω| ≤ osc h := by
  have hS : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by subst h0; exact j.elim0
  let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
  have : IsProbabilityMeasure μ := isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
  rw [feynmanKacParticleDiff_def, ← measureEval_dirac hh.1 (feynmanKacParticle E S i j ω)]
  exact (abs_measureEval_sub_le_probTvDist_mul_osc _ μ hh).trans
    (mul_le_of_le_one_left (osc_nonneg h) (probTvDist_le_one_aux _ μ))

/-- Bounded measurability of `feynmanKacParticleDiff` for $h \in \mathcal{B}_b(E_i)$. -/
lemma isBoundedMeasurable_feynmanKacParticleDiff {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (S i : ℕ) (j : Fin S)
    {h : E i → ℝ} (hh : IsBoundedMeasurable h) :
    IsBoundedMeasurable (feynmanKacParticleDiff η₀ M G S i j h) := by
  have hS : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by subst h0; exact j.elim0
  have hm1 : Measurable (fun ω ↦ h (feynmanKacParticle E S i j ω)) :=
    hh.1.comp (measurable_feynmanKacParticle S i j)
  have hm2 : Measurable (fun ω ↦ measureEval (feynmanKacPredRef η₀ M G
      (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) h) :=
    (measurable_measureEval_feynmanKacPredRef hreg hS i hh (i * S) le_rfl).mono
      ((feynmanKacParticleFiltration E S).le (i * S)) le_rfl
  exact ⟨hm1.sub hm2, osc h, abs_feynmanKacParticleDiff_le_osc hreg S i j hh⟩

/-- Martingale-difference centering $\mathbb{E}[h(\xi_i^{(j)}) - \widehat{\eta}_i^S(h) \mid
\mathcal{F}_{i S + j}^S] = 0$ almost surely. -/
theorem condExp_feynmanKacParticleDiff_ae_eq_zero {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (S i : ℕ) (j : Fin S)
    {h : E i → ℝ} (hh : IsBoundedMeasurable h) :
    (feynmanKacParticleLaw η₀ M G S)[feynmanKacParticleDiff η₀ M G S i j h |
        feynmanKacParticleFiltration E S (i * S + j.1)]
      =ᵐ[feynmanKacParticleLaw η₀ M G S] 0 := by
  let P := feynmanKacParticleLaw η₀ M G S
  have : IsProbabilityMeasure P := isProbabilityMeasure_feynmanKacParticleLaw hreg S
  have hS : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by subst h0; exact j.elim0
  let m := i * S + j.1
  let c : FeynmanKacParticleSpace E S → ℝ :=
    fun ω ↦ measureEval (feynmanKacPredRef η₀ M G
      (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) h
  have hc_sm : StronglyMeasurable[feynmanKacParticleFiltration E S m] c :=
    (measurable_measureEval_feynmanKacPredRef hreg hS i hh m
      (Nat.le_add_right _ _)).stronglyMeasurable
  have hc_int : Integrable c P := by
    have hdiff := (isBoundedMeasurable_feynmanKacParticleDiff hreg S i j hh).integrable_finite
      (μ := P)
    have hpart := (isBoundedMeasurable_comp hh
      (measurable_feynmanKacParticle S i j)).integrable_finite (μ := P)
    have heq : c = (fun ω ↦ h (feynmanKacParticle E S i j ω)) -
        feynmanKacParticleDiff η₀ M G S i j h := by
      ext ω; simp [c, feynmanKacParticleDiff_def]
    rw [heq]; exact hpart.sub hdiff
  have hpart_int : Integrable (fun ω ↦ h (feynmanKacParticle E S i j ω)) P :=
    (isBoundedMeasurable_comp hh (measurable_feynmanKacParticle S i j)).integrable_finite
  have hcond_part : P[fun ω ↦ h (feynmanKacParticle E S i j ω) |
      feynmanKacParticleFiltration E S m] =ᵐ[P] c := by
    cases i with
    | zero =>
      have hm0 : m = j.1 := by simp [m]
      rw [hm0]
      simpa [c, feynmanKacPredRef_zero] using condExp_feynmanKacParticle_zero_ae_eq hreg S j hh
    | succ k =>
      simpa [m, c, feynmanKacPredRef_succ] using
        condExp_feynmanKacParticle_succ_ae_eq hreg S k j hh
  have hsub := condExp_sub hpart_int hc_int (feynmanKacParticleFiltration E S m)
  have hc_cond : P[c | feynmanKacParticleFiltration E S m] = c :=
    condExp_of_stronglyMeasurable ((feynmanKacParticleFiltration E S).le m) hc_sm hc_int
  filter_upwards [hsub, hcond_part] with ω h1 h2
  change (P[(fun ω' ↦ h (feynmanKacParticle E S i j ω')) - c |
    feynmanKacParticleFiltration E S m]) ω = 0
  rw [h1, Pi.sub_apply, h2, hc_cond, sub_self]

/-- Conditional variance identity $\mathbb{E}[(h(\xi_i^{(j)}) - \widehat{\eta}_i^S(h))^2 \mid
\mathcal{F}_{i S + j}^S] = \widehat{\eta}_i^S((h - \widehat{\eta}_i^S(h))^2)$ a.e. -/
theorem condExp_sq_feynmanKacParticleDiff_ae_eq {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (S i : ℕ) (j : Fin S)
    {h : E i → ℝ} (hh : IsBoundedMeasurable h) :
    (feynmanKacParticleLaw η₀ M G S)[fun ω ↦ (feynmanKacParticleDiff η₀ M G S i j h ω) ^ 2 |
        feynmanKacParticleFiltration E S (i * S + j.1)]
      =ᵐ[feynmanKacParticleLaw η₀ M G S]
      fun ω ↦
        let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
        measureEval μ (fun x ↦ (h x - measureEval μ h) ^ 2) := by
  let P := feynmanKacParticleLaw η₀ M G S
  have : IsProbabilityMeasure P := isProbabilityMeasure_feynmanKacParticleLaw hreg S
  have hS : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by subst h0; exact j.elim0
  let m := i * S + j.1
  let c : FeynmanKacParticleSpace E S → ℝ :=
    fun ω ↦ measureEval (feynmanKacPredRef η₀ M G
      (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) h
  have hc_sm : StronglyMeasurable[feynmanKacParticleFiltration E S m] c :=
    (measurable_measureEval_feynmanKacPredRef hreg hS i hh m
      (Nat.le_add_right _ _)).stronglyMeasurable
  have hprob : ∀ ω, IsProbabilityMeasure
      (feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) :=
    fun ω ↦ isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
  have hc_bm : IsBoundedMeasurable c :=
    ⟨(hc_sm.mono ((feynmanKacParticleFiltration E S).le m)).measurable, supNorm h,
      fun ω ↦ by have := hprob ω; exact abs_measureEval_le_supNorm _ hh.bddAbove_abs⟩
  have hh2 : IsBoundedMeasurable (fun x ↦ h x ^ 2) := isBoundedMeasurable_sq hh
  have hc2_sm : StronglyMeasurable[feynmanKacParticleFiltration E S m] (fun ω ↦ c ω ^ 2) :=
    hc_sm.pow 2
  have hc2_bm : IsBoundedMeasurable (fun ω ↦ c ω ^ 2) := isBoundedMeasurable_sq hc_bm
  let f_sq : FeynmanKacParticleSpace E S → ℝ := fun ω ↦ h (feynmanKacParticle E S i j ω) ^ 2
  let f_lin : FeynmanKacParticleSpace E S → ℝ :=
    (fun ω ↦ -2 * c ω) * fun ω ↦ h (feynmanKacParticle E S i j ω)
  let f_c2 : FeynmanKacParticleSpace E S → ℝ := fun ω ↦ c ω ^ 2
  have hprod_int : Integrable f_lin P :=
    ((hc_bm.const_mul (-2)).mul
      (isBoundedMeasurable_comp hh (measurable_feynmanKacParticle S i j))).integrable_finite
  have hsq_int : Integrable f_sq P :=
    (isBoundedMeasurable_comp hh2 (measurable_feynmanKacParticle S i j)).integrable_finite
  have hcond_h : P[fun ω ↦ h (feynmanKacParticle E S i j ω) |
      feynmanKacParticleFiltration E S m] =ᵐ[P] c := by
    cases i with
    | zero =>
      have hm0 : m = j.1 := by simp [m]
      rw [hm0]
      simpa [c, feynmanKacPredRef_zero] using condExp_feynmanKacParticle_zero_ae_eq hreg S j hh
    | succ k =>
      simpa [m, c, feynmanKacPredRef_succ] using
        condExp_feynmanKacParticle_succ_ae_eq hreg S k j hh
  have hcond_h2 : P[f_sq | feynmanKacParticleFiltration E S m] =ᵐ[P]
      fun ω ↦ measureEval (feynmanKacPredRef η₀ M G
        (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) (fun x ↦ h x ^ 2) := by
    cases i with
    | zero =>
      have hm0 : m = j.1 := by simp [m]
      rw [hm0]
      simpa [f_sq, m, feynmanKacPredRef_zero] using
        condExp_feynmanKacParticle_zero_ae_eq hreg S j hh2
    | succ k =>
      simpa [f_sq, m, feynmanKacPredRef_succ] using
        condExp_feynmanKacParticle_succ_ae_eq hreg S k j hh2
  have hexpand : (fun ω ↦ (feynmanKacParticleDiff η₀ M G S i j h ω) ^ 2) =
      (f_sq + f_lin) + f_c2 := by
    ext ω
    simp only [feynmanKacParticleDiff_def, f_sq, f_lin, f_c2, c, Pi.add_apply, Pi.mul_apply]
    ring
  rw [hexpand]
  have hpart_int : Integrable (fun ω ↦ h (feynmanKacParticle E S i j ω)) P :=
    (isBoundedMeasurable_comp hh (measurable_feynmanKacParticle S i j)).integrable_finite
  have hpull : P[f_lin | feynmanKacParticleFiltration E S m] =ᵐ[P]
      (fun ω ↦ -2 * c ω) *
        P[fun ω ↦ h (feynmanKacParticle E S i j ω) | feynmanKacParticleFiltration E S m] :=
    condExp_mul_of_stronglyMeasurable_left (hc_sm.const_mul (-2)) hprod_int hpart_int
  have hadd1 := condExp_add hsq_int hprod_int (feynmanKacParticleFiltration E S m)
  have hadd2 := condExp_add (hsq_int.add hprod_int) hc2_bm.integrable_finite
    (feynmanKacParticleFiltration E S m)
  have hc2_cond : P[f_c2 | feynmanKacParticleFiltration E S m] = f_c2 :=
    condExp_of_stronglyMeasurable ((feynmanKacParticleFiltration E S).le m) hc2_sm
      hc2_bm.integrable_finite
  filter_upwards [hadd2, hadd1, hpull, hcond_h, hcond_h2] with ω h1 h2 h3 h4 h5
  have := hprob ω
  let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
  have hvar : measureEval μ (fun x ↦ (h x - measureEval μ h) ^ 2) =
      measureEval μ (fun x ↦ h x ^ 2) - (measureEval μ h) ^ 2 := by
    have h12 := measureEval_add (μ := μ)
      (f := fun x ↦ h x ^ 2 - 2 * measureEval μ h * h x)
      (g := fun _ ↦ (measureEval μ h) ^ 2)
      (hh2.integrable_finite.sub ((hh.const_mul _).integrable_finite)) (integrable_const _)
    have hpt : (fun x ↦ (h x - measureEval μ h) ^ 2) =
        fun x ↦ (h x ^ 2 - 2 * measureEval μ h * h x) + (measureEval μ h) ^ 2 := by
      ext x; ring
    rw [hpt, h12, measureEval_sub hh2.integrable_finite ((hh.const_mul _).integrable_finite),
      measureEval_const_mul, measureEval_const]
    ring
  change (P[(f_sq + f_lin) + f_c2 | feynmanKacParticleFiltration E S m]) ω = _
  rw [h1, Pi.add_apply, h2, Pi.add_apply, hc2_cond, h3, Pi.mul_apply, h4, h5]
  dsimp only [f_c2, c, μ] at hvar ⊢
  linarith [hvar]

private lemma popoviciu_variance_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {h : α → ℝ} (hh : IsBoundedMeasurable h) :
    measureEval μ (fun x ↦ (h x - measureEval μ h) ^ 2) ≤ osc h ^ 2 / 4 := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure μ
  let mid : ℝ := (sSup (Set.range h) + sInf (Set.range h)) / 2
  have hbelow : BddBelow (Set.range h) := by
    rcases hh.2 with ⟨B, hB⟩
    exact ⟨-B, by rintro _ ⟨x, rfl⟩; linarith [(abs_le.mp (hB x)).1]⟩
  have habove : BddAbove (Set.range h) := by
    rcases hh.2 with ⟨B, hB⟩
    exact ⟨B, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hB x)).2⟩
  have hosc_ge : sSup (Set.range h) - sInf (Set.range h) ≤ osc h := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨x₁, rfl⟩, hx₁⟩ := exists_lt_of_lt_csSup (Set.range_nonempty h)
      (sub_lt_self (sSup (Set.range h)) (half_pos hε))
    obtain ⟨_, ⟨x₂, rfl⟩, hx₂⟩ := exists_lt_of_csInf_lt (Set.range_nonempty h)
      (lt_add_of_pos_right (sInf (Set.range h)) (half_pos hε))
    have hdiff := (le_abs_self (h x₁ - h x₂)).trans (abs_sub_le_osc hh.bddAbove_osc x₁ x₂)
    linarith
  have hmid_bdd : ∀ x, (h x - mid) ^ 2 ≤ osc h ^ 2 / 4 := fun x ↦ by
    have h1 : sInf (Set.range h) ≤ h x := csInf_le hbelow (Set.mem_range_self x)
    have h2 : h x ≤ sSup (Set.range h) := le_csSup habove (Set.mem_range_self x)
    have habs : |h x - mid| ≤ osc h / 2 := by
      rw [abs_le]; dsimp [mid]; constructor <;> linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    linarith [show (osc h / 2) ^ 2 = osc h ^ 2 / 4 by ring]
  have hc1 : Integrable (fun x ↦ (h x - measureEval μ h) ^ 2) μ :=
    (isBoundedMeasurable_sq (isBoundedMeasurable_sub_const hh _)).integrable_finite
  have hc2 : Integrable
      (fun x ↦ 2 * (measureEval μ h - mid) * (h x - measureEval μ h)) μ :=
    ((isBoundedMeasurable_sub_const hh _).const_mul _).integrable_finite
  have heval2 : measureEval μ
      (fun x ↦ 2 * (measureEval μ h - mid) * (h x - measureEval μ h)) = 0 := by
    rw [measureEval_const_mul, measureEval_sub_const μ hh.integrable_finite, sub_self, mul_zero]
  have h12 := measureEval_add (μ := μ)
    (f := fun x ↦ (h x - measureEval μ h) ^ 2 +
      2 * (measureEval μ h - mid) * (h x - measureEval μ h))
    (g := fun _ ↦ (measureEval μ h - mid) ^ 2)
    (hc1.add hc2) (integrable_const _)
  have h11 := measureEval_add (μ := μ)
    (f := fun x ↦ (h x - measureEval μ h) ^ 2)
    (g := fun x ↦ 2 * (measureEval μ h - mid) * (h x - measureEval μ h))
    hc1 hc2
  have hdecomp : (fun x ↦ (h x - mid) ^ 2) =
      fun x ↦ ((h x - measureEval μ h) ^ 2 +
        2 * (measureEval μ h - mid) * (h x - measureEval μ h)) +
        (measureEval μ h - mid) ^ 2 := by
    ext x; ring
  have htot : measureEval μ (fun x ↦ (h x - mid) ^ 2) =
      measureEval μ (fun x ↦ (h x - measureEval μ h) ^ 2) + (measureEval μ h - mid) ^ 2 := by
    rw [hdecomp, h12, h11, heval2, measureEval_const, add_zero]
  have hbias : measureEval μ (fun x ↦ (h x - measureEval μ h) ^ 2) ≤
      measureEval μ (fun x ↦ (h x - mid) ^ 2) := by
    linarith [sq_nonneg (measureEval μ h - mid)]
  exact hbias.trans ((measureEval_mono
    (isBoundedMeasurable_sq (isBoundedMeasurable_sub_const hh mid)).integrable_finite
    (integrable_const _) hmid_bdd).trans_eq (measureEval_const μ _))

private lemma condExp_mul_feynmanKacParticleDiff_ae_eq {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (S i : ℕ) (j : Fin S)
    {g1 g2 : E i → ℝ} (hg1 : IsBoundedMeasurable g1) (hg2 : IsBoundedMeasurable g2) :
    (feynmanKacParticleLaw η₀ M G S)[fun ω ↦
        feynmanKacParticleDiff η₀ M G S i j g1 ω *
          feynmanKacParticleDiff η₀ M G S i j g2 ω |
        feynmanKacParticleFiltration E S (i * S + j.1)]
      =ᵐ[feynmanKacParticleLaw η₀ M G S]
      fun ω ↦
        let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
        measureEval μ (fun x ↦ (g1 x - measureEval μ g1) * (g2 x - measureEval μ g2)) := by
  let P := feynmanKacParticleLaw η₀ M G S
  have : IsProbabilityMeasure P := isProbabilityMeasure_feynmanKacParticleLaw hreg S
  have hS : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by subst h0; exact j.elim0
  let mj := i * S + j.1
  have hpol : (fun ω ↦ feynmanKacParticleDiff η₀ M G S i j g1 ω *
        feynmanKacParticleDiff η₀ M G S i j g2 ω) =
      (1 / 2 : ℝ) • ((fun ω ↦ (feynmanKacParticleDiff η₀ M G S i j (g1 + g2) ω) ^ 2) -
        ((fun ω ↦ (feynmanKacParticleDiff η₀ M G S i j g1 ω) ^ 2) +
          fun ω ↦ (feynmanKacParticleDiff η₀ M G S i j g2 ω) ^ 2)) := by
    ext ω
    let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
    have : IsProbabilityMeasure μ := isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
    have hadd_eval : measureEval μ (g1 + g2) = measureEval μ g1 + measureEval μ g2 :=
      measureEval_add hg1.integrable_finite hg2.integrable_finite
    simp only [feynmanKacParticleDiff_def, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      Pi.add_apply]
    change (g1 (feynmanKacParticle E S i j ω) - measureEval μ g1) *
        (g2 (feynmanKacParticle E S i j ω) - measureEval μ g2) =
      1 / 2 * (((g1 + g2) (feynmanKacParticle E S i j ω) - measureEval μ (g1 + g2)) ^ 2 -
        ((g1 (feynmanKacParticle E S i j ω) - measureEval μ g1) ^ 2 +
          (g2 (feynmanKacParticle E S i j ω) - measureEval μ g2) ^ 2))
    rw [Pi.add_apply, hadd_eval]
    ring
  rw [hpol]
  have hg12 : IsBoundedMeasurable (g1 + g2) := hg1.add hg2
  have hs12_int := (isBoundedMeasurable_sq
    (isBoundedMeasurable_feynmanKacParticleDiff hreg S i j hg12)).integrable_finite (μ := P)
  have hs1_int := (isBoundedMeasurable_sq
    (isBoundedMeasurable_feynmanKacParticleDiff hreg S i j hg1)).integrable_finite (μ := P)
  have hs2_int := (isBoundedMeasurable_sq
    (isBoundedMeasurable_feynmanKacParticleDiff hreg S i j hg2)).integrable_finite (μ := P)
  have hsmul := condExp_smul (1 / 2 : ℝ)
    ((fun ω ↦ (feynmanKacParticleDiff η₀ M G S i j (g1 + g2) ω) ^ 2) -
      ((fun ω ↦ (feynmanKacParticleDiff η₀ M G S i j g1 ω) ^ 2) +
        fun ω ↦ (feynmanKacParticleDiff η₀ M G S i j g2 ω) ^ 2))
    (feynmanKacParticleFiltration E S mj) (μ := P)
  have hsub := condExp_sub hs12_int (hs1_int.add hs2_int) (feynmanKacParticleFiltration E S mj)
  have hadd := condExp_add hs1_int hs2_int (feynmanKacParticleFiltration E S mj)
  filter_upwards [hsmul, hsub, hadd,
    condExp_sq_feynmanKacParticleDiff_ae_eq hreg S i j hg12,
    condExp_sq_feynmanKacParticleDiff_ae_eq hreg S i j hg1,
    condExp_sq_feynmanKacParticleDiff_ae_eq hreg S i j hg2] with ω h1 h2 h3 hc12 hc1 hc2
  let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
  have : IsProbabilityMeasure μ := isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
  have hadd_eval : measureEval μ (g1 + g2) = measureEval μ g1 + measureEval μ g2 :=
    measureEval_add hg1.integrable_finite hg2.integrable_finite
  have hpol_μ : measureEval μ (fun x ↦ (g1 x - measureEval μ g1) * (g2 x - measureEval μ g2)) =
      (1 / 2 : ℝ) * (measureEval μ (fun x ↦ ((g1 + g2) x - measureEval μ (g1 + g2)) ^ 2) -
        (measureEval μ (fun x ↦ (g1 x - measureEval μ g1) ^ 2) +
          measureEval μ (fun x ↦ (g2 x - measureEval μ g2) ^ 2))) := by
    have hi12 : Integrable (fun x ↦ ((g1 + g2) x - measureEval μ (g1 + g2)) ^ 2) μ :=
      (isBoundedMeasurable_sq (isBoundedMeasurable_sub_const hg12 (measureEval μ (g1 + g2))))
        |>.integrable_finite
    have hi1 : Integrable (fun x ↦ (g1 x - measureEval μ g1) ^ 2) μ :=
      (isBoundedMeasurable_sq (isBoundedMeasurable_sub_const hg1 (measureEval μ g1)))
        |>.integrable_finite
    have hi2 : Integrable (fun x ↦ (g2 x - measureEval μ g2) ^ 2) μ :=
      (isBoundedMeasurable_sq (isBoundedMeasurable_sub_const hg2 (measureEval μ g2)))
        |>.integrable_finite
    have ha12 := measureEval_add (μ := μ)
      (f := fun x ↦ (g1 x - measureEval μ g1) ^ 2)
      (g := fun x ↦ (g2 x - measureEval μ g2) ^ 2) hi1 hi2
    have hsub12 := measureEval_sub (μ := μ)
      (f := fun x ↦ ((g1 + g2) x - measureEval μ (g1 + g2)) ^ 2)
      (g := fun x ↦ (g1 x - measureEval μ g1) ^ 2 + (g2 x - measureEval μ g2) ^ 2)
      hi12 (hi1.add hi2)
    rw [← ha12, ← hsub12, ← measureEval_const_mul]
    congr 1; ext x
    simp only [Pi.add_apply, hadd_eval]
    ring
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, Pi.add_apply, hc12, hc1, hc2]
  exact hpol_μ.symm

/-- Exact $L^2$ local-sampling variance identity and oscillation bound at generation $i$: for
$1 \le S$ and any $h \in \mathcal{B}_b(E_i)$,
$\mathbb{E}[((\eta_i^S - \widehat{\eta}_i^S)(h))^2] = S^{-1} \mathbb{E}[\widehat{\eta}_i^S((h -
\widehat{\eta}_i^S(h))^2)] \le \frac{\mathrm{osc}(h)^2}{4 S}$. -/
theorem integral_sq_feynmanKacParticleLocalError {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) {S : ℕ} (hS : 1 ≤ S) (i : ℕ)
    {h : E i → ℝ} (hh : IsBoundedMeasurable h) :
    (∫ ω, (measureEval (feynmanKacParticleEmpirical E S i ω) h -
        measureEval (feynmanKacPredRef η₀ M G
          (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) h) ^ 2
        ∂feynmanKacParticleLaw η₀ M G S =
      (S : ℝ)⁻¹ * ∫ ω,
        (let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
         measureEval μ (fun x ↦ (h x - measureEval μ h) ^ 2))
        ∂feynmanKacParticleLaw η₀ M G S) ∧
    (∫ ω, (measureEval (feynmanKacParticleEmpirical E S i ω) h -
        measureEval (feynmanKacPredRef η₀ M G
          (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) h) ^ 2
        ∂feynmanKacParticleLaw η₀ M G S ≤ osc h ^ 2 / (4 * (S : ℝ))) := by
  let P := feynmanKacParticleLaw η₀ M G S
  have : IsProbabilityMeasure P := isProbabilityMeasure_feynmanKacParticleLaw hreg S
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  let D : Fin S → FeynmanKacParticleSpace E S → ℝ :=
    fun j ↦ feynmanKacParticleDiff η₀ M G S i j h
  have hD_bm : ∀ j, IsBoundedMeasurable (D j) :=
    fun j ↦ isBoundedMeasurable_feynmanKacParticleDiff hreg S i j hh
  have hD_meas : ∀ j : Fin S,
      Measurable[feynmanKacParticleFiltration E S (i * S + j.1 + 1)] (D j) := fun j ↦ by
    have hm1 : Measurable[feynmanKacParticleFiltration E S (i * S + j.1 + 1)]
        (fun ω ↦ h (feynmanKacParticle E S i j ω)) :=
      hh.1.comp (measurable_feynmanKacParticle_immediate j)
    have hm2 := measurable_measureEval_feynmanKacPredRef hreg hS i hh (i * S + j.1 + 1) (by omega)
    exact hm1.sub hm2
  have horth : ∀ j₁ j₂ : Fin S, j₁ ≠ j₂ → ∫ ω, D j₁ ω * D j₂ ω ∂P = 0 := by
    intro j₁ j₂ hne
    wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
    · have hgt : j₂.1 < j₁.1 := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm
      simpa only [mul_comm] using this j₂ j₁ hne.symm hgt
    let m2 := i * S + j₂.1
    have hm12 : i * S + j₁.1 + 1 ≤ m2 := by omega
    have hD1_sm : StronglyMeasurable[feynmanKacParticleFiltration E S m2] (D j₁) :=
      ((hD_meas j₁).mono ((feynmanKacParticleFiltration E S).mono hm12) le_rfl).stronglyMeasurable
    have hprod_int : Integrable (D j₁ * D j₂) P := ((hD_bm j₁).mul (hD_bm j₂)).integrable_finite
    have hpull := condExp_mul_of_stronglyMeasurable_left hD1_sm hprod_int
      (hD_bm j₂).integrable_finite
    have hzero := condExp_feynmanKacParticleDiff_ae_eq_zero hreg S i j₂ hh
    have hpt : (fun ω ↦ D j₁ ω * D j₂ ω) = D j₁ * D j₂ := rfl
    rw [hpt, ← integral_condExp ((feynmanKacParticleFiltration E S).le m2)]
    have hae0 : (P[D j₁ * D j₂ | feynmanKacParticleFiltration E S m2]) =ᵐ[P]
        (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hpull, hzero] with ω h1 h2
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    exact (integral_congr_ae hae0).trans (by simp)
  have havg : ∀ ω, measureEval (feynmanKacParticleEmpirical E S i ω) h -
      measureEval (feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) h =
      (S : ℝ)⁻¹ * ∑ j : Fin S, D j ω := fun ω ↦ by
    rw [measureEval_feynmanKacParticleEmpirical hS i ω hh.1]
    simp only [D, feynmanKacParticleDiff_def, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ hSpos.ne', one_mul]
  let V : FeynmanKacParticleSpace E S → ℝ := fun ω ↦
    let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
    measureEval μ (fun x ↦ (h x - measureEval μ h) ^ 2)
  have hDj_sq : ∀ j : Fin S, ∫ ω, D j ω ^ 2 ∂P = ∫ ω, V ω ∂P := fun j ↦ by
    rw [← integral_condExp ((feynmanKacParticleFiltration E S).le (i * S + j.1))]
    exact integral_congr_ae (condExp_sq_feynmanKacParticleDiff_ae_eq hreg S i j hh)
  have hsum_sq : ∫ ω, (∑ j : Fin S, D j ω) ^ 2 ∂P = (S : ℝ) * ∫ ω, V ω ∂P := by
    have hexp : (fun ω ↦ (∑ j : Fin S, D j ω) ^ 2) =
        fun ω ↦ ∑ j₁ : Fin S, ∑ j₂ : Fin S, D j₁ ω * D j₂ ω := by
      ext ω; rw [sq, Finset.sum_mul_sum]
    have hint2 : ∀ j₁ : Fin S, Integrable (fun ω ↦ ∑ j₂ : Fin S, D j₁ ω * D j₂ ω) P := fun j₁ ↦
      integrable_finset_sum_aux Finset.univ (fun j₂ ω ↦ D j₁ ω * D j₂ ω)
        (fun j₂ _ ↦ ((hD_bm j₁).mul (hD_bm j₂)).integrable_finite)
    rw [hexp, integral_finsetSum Finset.univ fun j₁ _ ↦ hint2 j₁]
    have hinner : ∀ j₁ : Fin S,
        ∫ ω, (∑ j₂ : Fin S, D j₁ ω * D j₂ ω) ∂P = ∫ ω, V ω ∂P := fun j₁ ↦ by
      rw [integral_finsetSum Finset.univ (f := fun j₂ ω ↦ D j₁ ω * D j₂ ω) fun j₂ _ ↦
        ((hD_bm j₁).mul (hD_bm j₂)).integrable_finite]
      have hterm : ∀ j₂ : Fin S, ∫ ω, D j₁ ω * D j₂ ω ∂P =
          if j₂ = j₁ then ∫ ω, V ω ∂P else 0 := fun j₂ ↦ by
        by_cases hj : j₂ = j₁
        · subst hj; simpa only [sq, ite_true] using hDj_sq j₂
        · rw [ite_eq_right hj]; exact horth j₁ j₂ (Ne.symm hj)
      simp_rw [hterm]
      simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hid : ∫ ω, (measureEval (feynmanKacParticleEmpirical E S i ω) h -
        measureEval (feynmanKacPredRef η₀ M G
          (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) h) ^ 2 ∂P =
      (S : ℝ)⁻¹ * ∫ ω, V ω ∂P := by
    have hpt : (fun ω ↦ (measureEval (feynmanKacParticleEmpirical E S i ω) h -
          measureEval (feynmanKacPredRef η₀ M G
            (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) h) ^ 2) =
        fun ω ↦ ((S : ℝ)⁻¹ ^ 2) * (∑ j : Fin S, D j ω) ^ 2 := by
      ext ω; rw [havg ω, mul_pow]
    rw [hpt, integral_const_mul, hsum_sq]
    field_simp [hSpos.ne']
  refine ⟨hid, ?_⟩
  rw [hid]
  have hV_int : Integrable V P := by
    let j0 : Fin S := ⟨0, hS⟩
    exact integrable_condExp.congr (condExp_sq_feynmanKacParticleDiff_ae_eq hreg S i j0 hh)
  have hint_le : ∫ ω, V ω ∂P ≤ osc h ^ 2 / 4 :=
    (integral_mono hV_int (integrable_const _) fun ω ↦ by
      have := isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
      exact popoviciu_variance_le _ hh).trans_eq (by simp)
  calc (S : ℝ)⁻¹ * ∫ ω, V ω ∂P
      ≤ (S : ℝ)⁻¹ * (osc h ^ 2 / 4) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hSpos.le)
    _ = osc h ^ 2 / (4 * (S : ℝ)) := by ring

private lemma integral_sq_backwardOsc_localError_le {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) {S : ℕ} (hS : 1 ≤ S) {i t : ℕ} (hit : i ≤ t)
    {f : E t → ℝ} (hf : MemOscOne f) :
    let Δ : FeynmanKacParticleSpace E S → ℝ := fun ω ↦
      let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
      |measureEval (feynmanKacParticleEmpirical E S i ω) (feynmanKacBackwardOsc M G i t μ f) -
        measureEval μ (feynmanKacBackwardOsc M G i t μ f)|
    IsBoundedMeasurable Δ ∧
      ∫ ω, (Δ ω) ^ 2 ∂feynmanKacParticleLaw η₀ M G S ≤ 1 / (4 * (S : ℝ)) := by
  intro Δ
  let P := feynmanKacParticleLaw η₀ M G S
  have : IsProbabilityMeasure P := isProbabilityMeasure_feynmanKacParticleLaw hreg S
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hΔ_le1 : ∀ ω, |Δ ω| ≤ 1 := fun ω ↦ by
    let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
    have : IsProbabilityMeasure (feynmanKacParticleEmpirical E S i ω) :=
      isProbabilityMeasure_feynmanKacParticleEmpirical hS i ω
    have : IsProbabilityMeasure μ := isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
    have hbo := memOscOne_feynmanKacBackwardOsc hreg hit μ hf
    rw [abs_of_nonneg (abs_nonneg _)]
    exact (abs_measureEval_sub_le_probTvDist_mul_osc _ μ hbo.1).trans
      ((mul_le_mul (probTvDist_le_one_aux _ μ) hbo.2 (osc_nonneg _) zero_le_one).trans_eq
        (mul_one 1))
  let Sc : ℝ := dobrushinCoeff (feynmanKacMarkovKernel M G i t) *
    oscNorm (feynmanKacCompPotential M G i t)
  by_cases hSc : 0 < Sc
  · have := isMarkovKernel_feynmanKacMarkovKernel hreg hit
    let g1 : E i → ℝ := fun x ↦ Sc⁻¹ * feynmanKacCompPotential M G i t x *
      kernelMarkovOp (feynmanKacMarkovKernel M G i t) f x
    let g2 : E i → ℝ := fun x ↦ Sc⁻¹ * feynmanKacCompPotential M G i t x
    have hg1_bm : IsBoundedMeasurable g1 :=
      ((isBoundedMeasurable_feynmanKacCompPotential hreg hit).const_mul Sc⁻¹).mul
        (isBoundedMeasurable_kernelMarkovOp _ hf.1)
    have hg2_bm : IsBoundedMeasurable g2 :=
      (isBoundedMeasurable_feynmanKacCompPotential hreg hit).const_mul Sc⁻¹
    let c_ω : FeynmanKacParticleSpace E S → ℝ := fun ω ↦
      let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
      measureEval (boltzmannGibbs (feynmanKacCompPotential M G i t) μ)
        (kernelMarkovOp (feynmanKacMarkovKernel M G i t) f)
    have hc_meas : Measurable[feynmanKacParticleFiltration E S (i * S)] c_ω := by
      have hnum := measurable_measureEval_feynmanKacPredRef hreg hS i
        ((isBoundedMeasurable_feynmanKacCompPotential hreg hit).mul
          (isBoundedMeasurable_kernelMarkovOp (feynmanKacMarkovKernel M G i t) hf.1)) (i * S) le_rfl
      have hden := measurable_measureEval_feynmanKacPredRef hreg hS i
        (isBoundedMeasurable_feynmanKacCompPotential hreg hit) (i * S) le_rfl
      have hce : c_ω = fun ω ↦
          measureEval (feynmanKacPredRef η₀ M G
            (fun s ↦ feynmanKacParticleEmpirical E S s ω) i)
            (fun x ↦ feynmanKacCompPotential M G i t x *
              kernelMarkovOp (feynmanKacMarkovKernel M G i t) f x) /
          measureEval (feynmanKacPredRef η₀ M G
            (fun s ↦ feynmanKacParticleEmpirical E S s ω) i)
            (feynmanKacCompPotential M G i t) := by
        ext ω
        let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
        have : IsProbabilityMeasure μ :=
          isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
        exact measureEval_boltzmannGibbs
          (isBoundedMeasurable_feynmanKacCompPotential hreg hit).1
          (fun x ↦ (feynmanKacCompPotential_pos hreg hit x).le)
          (measureEval_feynmanKacCompPotential_pos hreg hit μ) _
      rw [hce]; exact hnum.div hden
    have hc_bdd : ∀ ω, |c_ω ω| ≤ supNorm f := fun ω ↦ by
      let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
      have : IsProbabilityMeasure μ := isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
      have : IsProbabilityMeasure (boltzmannGibbs (feynmanKacCompPotential M G i t) μ) :=
        isProbabilityMeasure_boltzmannGibbs
          (fun x ↦ (feynmanKacCompPotential_pos hreg hit x).le)
          (isBoundedMeasurable_feynmanKacCompPotential hreg hit).integrable_finite
          (measureEval_feynmanKacCompPotential_pos hreg hit μ)
      have hsup_op : supNorm (kernelMarkovOp (feynmanKacMarkovKernel M G i t) f) ≤ supNorm f :=
        supNorm_le_of_nonneg (supNorm_nonneg f) fun x ↦ by
          simpa only [measureEval_apply, kernelMarkovOp_apply] using
            abs_measureEval_le_supNorm (feynmanKacMarkovKernel M G i t x) hf.1.bddAbove_abs
      exact (abs_measureEval_le_supNorm _
        (isBoundedMeasurable_kernelMarkovOp (feynmanKacMarkovKernel M G i t)
          hf.1).bddAbove_abs).trans hsup_op
    have hbo_eq : ∀ ω x,
        feynmanKacBackwardOsc M G i t
          (feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) f x =
        g1 x - c_ω ω * g2 x := fun ω x ↦ by
      rw [feynmanKacBackwardOsc_def, ite_eq_left hSc, feynmanKacBackwardRaw_def]
      dsimp only [Sc, g1, g2, c_ω]; ring
    let D_rand : Fin S → FeynmanKacParticleSpace E S → ℝ := fun j ω ↦
      feynmanKacParticleDiff η₀ M G S i j g1 ω -
        c_ω ω * feynmanKacParticleDiff η₀ M G S i j g2 ω
    have hDr_eq : ∀ j ω, D_rand j ω =
        let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
        feynmanKacBackwardOsc M G i t μ f (feynmanKacParticle E S i j ω) -
          measureEval μ (feynmanKacBackwardOsc M G i t μ f) := fun j ω ↦ by
      let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
      have : IsProbabilityMeasure μ := isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
      have hlin : measureEval μ (feynmanKacBackwardOsc M G i t μ f) =
          measureEval μ g1 - c_ω ω * measureEval μ g2 := by
        have hfn : feynmanKacBackwardOsc M G i t μ f = fun x ↦ g1 x - c_ω ω * g2 x :=
          funext (hbo_eq ω)
        rw [hfn, measureEval_sub hg1_bm.integrable_finite
          ((hg2_bm.const_mul _).integrable_finite), measureEval_const_mul]
      change feynmanKacParticleDiff η₀ M G S i j g1 ω -
          c_ω ω * feynmanKacParticleDiff η₀ M G S i j g2 ω =
        feynmanKacBackwardOsc M G i t μ f (feynmanKacParticle E S i j ω) -
          measureEval μ (feynmanKacBackwardOsc M G i t μ f)
      rw [feynmanKacParticleDiff_def, feynmanKacParticleDiff_def, hbo_eq ω, hlin]
      dsimp only [μ]
      ring
    have hDr_bdd : ∀ j ω, |D_rand j ω| ≤ 1 := fun j ω ↦ by
      rw [hDr_eq j ω]
      dsimp only
      let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
      have : IsProbabilityMeasure μ := isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
      have hbo := memOscOne_feynmanKacBackwardOsc hreg hit μ hf
      have hd := measureEval_dirac hbo.1.1 (feynmanKacParticle E S i j ω)
      have htv := abs_measureEval_sub_le_probTvDist_mul_osc
        (Measure.dirac (feynmanKacParticle E S i j ω)) μ hbo.1
      rw [← hd]
      exact htv.trans ((mul_le_mul (probTvDist_le_one_aux _ μ) hbo.2
        (osc_nonneg _) zero_le_one).trans_eq (mul_one 1))
    have hDr_meas : ∀ j : Fin S,
        Measurable[feynmanKacParticleFiltration E S (i * S + j.1 + 1)] (D_rand j) := fun j ↦ by
      have hm_g1 : Measurable[feynmanKacParticleFiltration E S (i * S + j.1 + 1)]
          (feynmanKacParticleDiff η₀ M G S i j g1) :=
        (hg1_bm.1.comp (measurable_feynmanKacParticle_immediate j)).sub
          (measurable_measureEval_feynmanKacPredRef hreg hS i hg1_bm (i * S + j.1 + 1) (by omega))
      have hm_g2 : Measurable[feynmanKacParticleFiltration E S (i * S + j.1 + 1)]
          (feynmanKacParticleDiff η₀ M G S i j g2) :=
        (hg2_bm.1.comp (measurable_feynmanKacParticle_immediate j)).sub
          (measurable_measureEval_feynmanKacPredRef hreg hS i hg2_bm (i * S + j.1 + 1) (by omega))
      have hm_c : Measurable[feynmanKacParticleFiltration E S (i * S + j.1 + 1)] c_ω :=
        hc_meas.mono ((feynmanKacParticleFiltration E S).mono (by omega)) le_rfl
      exact hm_g1.sub (hm_c.mul hm_g2)
    have hDr_bm : ∀ j, IsBoundedMeasurable (D_rand j) := fun j ↦
      ⟨(hDr_meas j).mono ((feynmanKacParticleFiltration E S).le _) le_rfl, 1, hDr_bdd j⟩
    have hΔ_eq : Δ = fun ω ↦ |(S : ℝ)⁻¹ * ∑ j : Fin S, D_rand j ω| := by
      ext ω
      let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
      have : IsProbabilityMeasure μ := isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
      have hbo := memOscOne_feynmanKacBackwardOsc hreg hit μ hf
      dsimp only [Δ]
      rw [measureEval_feynmanKacParticleEmpirical hS i ω hbo.1.1]
      simp_rw [hDr_eq _ ω]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hSpos.ne', one_mul]
    have hΔ_meas : Measurable Δ := by
      rw [hΔ_eq]
      exact (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun j _ ↦ (hDr_bm j).1)).norm
    refine ⟨⟨hΔ_meas, 1, hΔ_le1⟩, ?_⟩
    have hDr_zero : ∀ j : Fin S,
        P[D_rand j | feynmanKacParticleFiltration E S (i * S + j.1)] =ᵐ[P] 0 := fun j ↦ by
      let mj := i * S + j.1
      have hc_sm : StronglyMeasurable[feynmanKacParticleFiltration E S mj] c_ω :=
        (hc_meas.mono ((feynmanKacParticleFiltration E S).mono (Nat.le_add_right _ _))
          le_rfl).stronglyMeasurable
      have hc_bm : IsBoundedMeasurable c_ω :=
        ⟨(hc_sm.mono ((feynmanKacParticleFiltration E S).le mj)).measurable,
          supNorm f, hc_bdd⟩
      have hd1_int := (isBoundedMeasurable_feynmanKacParticleDiff hreg S i j hg1_bm)
        |>.integrable_finite (μ := P)
      have hd2_int := (isBoundedMeasurable_feynmanKacParticleDiff hreg S i j hg2_bm)
        |>.integrable_finite (μ := P)
      have hmul_int : Integrable (c_ω * feynmanKacParticleDiff η₀ M G S i j g2) P :=
        (hc_bm.mul (isBoundedMeasurable_feynmanKacParticleDiff hreg S i j hg2_bm))
          |>.integrable_finite
      have hpull := condExp_mul_of_stronglyMeasurable_left hc_sm hmul_int hd2_int
      have hsub := condExp_sub hd1_int hmul_int (feynmanKacParticleFiltration E S mj)
      have hz1 := condExp_feynmanKacParticleDiff_ae_eq_zero hreg S i j hg1_bm
      have hz2 := condExp_feynmanKacParticleDiff_ae_eq_zero hreg S i j hg2_bm
      filter_upwards [hsub, hpull, hz1, hz2] with ω h1 h2 h3 h4
      change (P[feynmanKacParticleDiff η₀ M G S i j g1 -
        c_ω * feynmanKacParticleDiff η₀ M G S i j g2 |
        feynmanKacParticleFiltration E S mj]) ω = 0
      rw [h1, Pi.sub_apply, h2, Pi.mul_apply, h3, h4, Pi.zero_apply, mul_zero, sub_zero]
    have horth : ∀ j₁ j₂ : Fin S, j₁ ≠ j₂ → ∫ ω, D_rand j₁ ω * D_rand j₂ ω ∂P = 0 := by
      intro j₁ j₂ hne
      wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
      · have hgt : j₂.1 < j₁.1 := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm
        simpa only [mul_comm] using this j₂ j₁ hne.symm hgt
      let m2 := i * S + j₂.1
      have hm12 : i * S + j₁.1 + 1 ≤ m2 := by omega
      have hD1_sm : StronglyMeasurable[feynmanKacParticleFiltration E S m2] (D_rand j₁) :=
        ((hDr_meas j₁).mono ((feynmanKacParticleFiltration E S).mono hm12)
          le_rfl).stronglyMeasurable
      have hprod_int := ((hDr_bm j₁).mul (hDr_bm j₂)).integrable_finite (μ := P)
      have hpull := condExp_mul_of_stronglyMeasurable_left hD1_sm hprod_int
        (hDr_bm j₂).integrable_finite
      have hpt : (fun ω ↦ D_rand j₁ ω * D_rand j₂ ω) = D_rand j₁ * D_rand j₂ := rfl
      rw [hpt, ← integral_condExp ((feynmanKacParticleFiltration E S).le m2)]
      have hae0 : (P[D_rand j₁ * D_rand j₂ | feynmanKacParticleFiltration E S m2]) =ᵐ[P]
          (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hpull, hDr_zero j₂] with ω h1 h2
        rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
      exact (integral_congr_ae hae0).trans (by simp)
    have hDj_le : ∀ j : Fin S, ∫ ω, (D_rand j ω) ^ 2 ∂P ≤ 1 / 4 := fun j ↦ by
      let mj := i * S + j.1
      have hc_sm : StronglyMeasurable[feynmanKacParticleFiltration E S mj] c_ω :=
        (hc_meas.mono ((feynmanKacParticleFiltration E S).mono (Nat.le_add_right _ _))
          le_rfl).stronglyMeasurable
      have hc_bm : IsBoundedMeasurable c_ω :=
        ⟨(hc_sm.mono ((feynmanKacParticleFiltration E S).le mj)).measurable,
          supNorm f, hc_bdd⟩
      let d1 := feynmanKacParticleDiff η₀ M G S i j g1
      let d2 := feynmanKacParticleDiff η₀ M G S i j g2
      have hd1_bm := isBoundedMeasurable_feynmanKacParticleDiff hreg S i j hg1_bm
      have hd2_bm := isBoundedMeasurable_feynmanKacParticleDiff hreg S i j hg2_bm
      let t1 : FeynmanKacParticleSpace E S → ℝ := fun ω ↦ d1 ω ^ 2
      let t2 : FeynmanKacParticleSpace E S → ℝ := (fun ω ↦ -2 * c_ω ω) * (d1 * d2)
      let t3 : FeynmanKacParticleSpace E S → ℝ := c_ω ^ 2 * fun ω ↦ d2 ω ^ 2
      have ht1_int := (isBoundedMeasurable_sq hd1_bm).integrable_finite (μ := P)
      have ht2_int := ((hc_bm.const_mul (-2)).mul (hd1_bm.mul hd2_bm))
        |>.integrable_finite (μ := P)
      have ht3_int : Integrable t3 P := by
        have hbm := ((isBoundedMeasurable_sq hc_bm).mul (isBoundedMeasurable_sq hd2_bm))
        exact hbm.integrable_finite
      have hexp : (fun ω ↦ (D_rand j ω) ^ 2) = (t1 + t2) + t3 := by
        ext ω
        simp only [D_rand, d1, d2, t1, t2, t3, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
        ring
      have hpull2 := condExp_mul_of_stronglyMeasurable_left (hc_sm.const_mul (-2)) ht2_int
        (hd1_bm.mul hd2_bm).integrable_finite
      have hpull3 := condExp_mul_of_stronglyMeasurable_left (hc_sm.pow 2) ht3_int
        (isBoundedMeasurable_sq hd2_bm).integrable_finite
      have hadd1 := condExp_add ht1_int ht2_int (feynmanKacParticleFiltration E S mj)
      have hadd2 := condExp_add (ht1_int.add ht2_int) ht3_int
        (feynmanKacParticleFiltration E S mj)
      have hce_le : (P[fun ω ↦ (D_rand j ω) ^ 2 | feynmanKacParticleFiltration E S mj])
          ≤ᵐ[P] fun _ ↦ (1 / 4 : ℝ) := by
        rw [hexp]
        filter_upwards [hadd2, hadd1, hpull2, hpull3,
          condExp_sq_feynmanKacParticleDiff_ae_eq hreg S i j hg1_bm,
          condExp_mul_feynmanKacParticleDiff_ae_eq hreg S i j hg1_bm hg2_bm,
          condExp_sq_feynmanKacParticleDiff_ae_eq hreg S i j hg2_bm] with
          ω h1 h2 hp2 hp3 hq1 hq12 hq2
        let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
        have : IsProbabilityMeasure μ :=
          isProbabilityMeasure_feynmanKacPredRef_empirical hreg hS i ω
        have hbo := memOscOne_feynmanKacBackwardOsc hreg hit μ hf
        let h_ω := feynmanKacBackwardOsc M G i t μ f
        have hlin_eval : measureEval μ h_ω = measureEval μ g1 - c_ω ω * measureEval μ g2 := by
          have hfn : h_ω = fun x ↦ g1 x - c_ω ω * g2 x := funext (hbo_eq ω)
          rw [hfn, measureEval_sub hg1_bm.integrable_finite
            ((hg2_bm.const_mul _).integrable_finite), measureEval_const_mul]
        have hquad : measureEval μ (fun x ↦ (h_ω x - measureEval μ h_ω) ^ 2) =
            measureEval μ (fun x ↦ (g1 x - measureEval μ g1) ^ 2) +
              (-2 * c_ω ω) *
                measureEval μ (fun x ↦ (g1 x - measureEval μ g1) * (g2 x - measureEval μ g2)) +
              c_ω ω ^ 2 * measureEval μ (fun x ↦ (g2 x - measureEval μ g2) ^ 2) := by
          have hi1 : Integrable (fun x ↦ (g1 x - measureEval μ g1) ^ 2) μ :=
            (isBoundedMeasurable_sq (isBoundedMeasurable_sub_const hg1_bm (measureEval μ g1)))
              |>.integrable_finite
          have hi12 : Integrable
              (fun x ↦ (g1 x - measureEval μ g1) * (g2 x - measureEval μ g2)) μ :=
            ((isBoundedMeasurable_sub_const hg1_bm (measureEval μ g1)).mul
              (isBoundedMeasurable_sub_const hg2_bm (measureEval μ g2))).integrable_finite
          have hi2 : Integrable (fun x ↦ (g2 x - measureEval μ g2) ^ 2) μ :=
            (isBoundedMeasurable_sq (isBoundedMeasurable_sub_const hg2_bm (measureEval μ g2)))
              |>.integrable_finite
          have hfn_sq : (fun x ↦ (h_ω x - measureEval μ h_ω) ^ 2) =
              fun x ↦ ((g1 x - measureEval μ g1) ^ 2 +
                (-2 * c_ω ω) * ((g1 x - measureEval μ g1) * (g2 x - measureEval μ g2))) +
                c_ω ω ^ 2 * (g2 x - measureEval μ g2) ^ 2 := by
            ext x; dsimp only [h_ω]; rw [hbo_eq ω, hlin_eval]; ring
          have ha1 := measureEval_add (μ := μ)
            (f := fun x ↦ (g1 x - measureEval μ g1) ^ 2 +
              (-2 * c_ω ω) * ((g1 x - measureEval μ g1) * (g2 x - measureEval μ g2)))
            (g := fun x ↦ c_ω ω ^ 2 * (g2 x - measureEval μ g2) ^ 2)
            (hi1.add (hi12.const_mul _)) (hi2.const_mul _)
          have ha2 := measureEval_add (μ := μ)
            (f := fun x ↦ (g1 x - measureEval μ g1) ^ 2)
            (g := fun x ↦ (-2 * c_ω ω) *
              ((g1 x - measureEval μ g1) * (g2 x - measureEval μ g2)))
            hi1 (hi12.const_mul _)
          have hcm2 : measureEval μ (fun x ↦ c_ω ω ^ 2 * (g2 x - measureEval μ g2) ^ 2) =
              c_ω ω ^ 2 * measureEval μ (fun x ↦ (g2 x - measureEval μ g2) ^ 2) :=
            measureEval_const_mul μ (c_ω ω ^ 2) (fun x ↦ (g2 x - measureEval μ g2) ^ 2)
          rw [hfn_sq, ha1, ha2, measureEval_const_mul, hcm2]
        change (P[(t1 + t2) + t3 | feynmanKacParticleFiltration E S mj]) ω ≤ 1 / 4
        rw [h1, Pi.add_apply, h2, Pi.add_apply]
        dsimp only [t1, t2, t3] at hp2 hp3 ⊢
        rw [hp2, hp3, Pi.mul_apply, Pi.mul_apply, Pi.pow_apply]
        dsimp only [d1, d2] at hq1 hq12 hq2 ⊢
        change (P[fun ω' ↦ feynmanKacParticleDiff η₀ M G S i j g1 ω' ^ 2 |
            feynmanKacParticleFiltration E S mj]) ω +
          (-2 * c_ω ω) * (P[fun ω' ↦ feynmanKacParticleDiff η₀ M G S i j g1 ω' *
            feynmanKacParticleDiff η₀ M G S i j g2 ω' |
            feynmanKacParticleFiltration E S mj]) ω +
          c_ω ω ^ 2 * (P[fun ω' ↦ feynmanKacParticleDiff η₀ M G S i j g2 ω' ^ 2 |
            feynmanKacParticleFiltration E S mj]) ω ≤ 1 / 4
        rw [hq1, hq12, hq2]
        dsimp only [μ] at hquad ⊢
        rw [← hquad]
        have hpop := popoviciu_variance_le μ hbo.1
        have hosc1 : osc h_ω ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (osc_nonneg h_ω) hbo.2 2
          simpa using this
        linarith
      rw [← integral_condExp ((feynmanKacParticleFiltration E S).le mj)]
      exact (integral_mono_ae integrable_condExp (integrable_const _) hce_le).trans_eq (by simp)
    have hsum_le : ∫ ω, (∑ j : Fin S, D_rand j ω) ^ 2 ∂P ≤ (S : ℝ) * (1 / 4) := by
      have hexp : (fun ω ↦ (∑ j : Fin S, D_rand j ω) ^ 2) =
          fun ω ↦ ∑ j₁ : Fin S, ∑ j₂ : Fin S, D_rand j₁ ω * D_rand j₂ ω := by
        ext ω; rw [sq, Finset.sum_mul_sum]
      have hint2 : ∀ j₁ : Fin S,
          Integrable (fun ω ↦ ∑ j₂ : Fin S, D_rand j₁ ω * D_rand j₂ ω) P := fun j₁ ↦
        integrable_finset_sum_aux Finset.univ (fun j₂ ω ↦ D_rand j₁ ω * D_rand j₂ ω)
          (fun j₂ _ ↦ ((hDr_bm j₁).mul (hDr_bm j₂)).integrable_finite)
      rw [hexp, integral_finsetSum Finset.univ fun j₁ _ ↦ hint2 j₁]
      have hinner : ∀ j₁ : Fin S,
          ∫ ω, (∑ j₂ : Fin S, D_rand j₁ ω * D_rand j₂ ω) ∂P ≤ 1 / 4 := fun j₁ ↦ by
        rw [integral_finsetSum Finset.univ (f := fun j₂ ω ↦ D_rand j₁ ω * D_rand j₂ ω) fun j₂ _ ↦
          ((hDr_bm j₁).mul (hDr_bm j₂)).integrable_finite]
        have hterm : ∀ j₂ : Fin S, ∫ ω, D_rand j₁ ω * D_rand j₂ ω ∂P =
            if j₂ = j₁ then ∫ ω, (D_rand j₁ ω) ^ 2 ∂P else 0 := fun j₂ ↦ by
          by_cases hj : j₂ = j₁
          · subst hj; simp [sq]
          · rw [ite_eq_right hj]; exact horth j₁ j₂ (Ne.symm hj)
        simp_rw [hterm]
        simpa using hDj_le j₁
      calc ∑ j₁ : Fin S, ∫ ω, (∑ j₂ : Fin S, D_rand j₁ ω * D_rand j₂ ω) ∂P
          ≤ ∑ _ : Fin S, (1 / 4 : ℝ) := Finset.sum_le_sum fun j₁ _ ↦ hinner j₁
        _ = (S : ℝ) * (1 / 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hΔ2 : (fun ω ↦ (Δ ω) ^ 2) =
        fun ω ↦ ((S : ℝ)⁻¹ ^ 2) * (∑ j : Fin S, D_rand j ω) ^ 2 := by
      ext ω; rw [hΔ_eq, sq_abs, mul_pow]
    rw [hΔ2, integral_const_mul]
    calc ((S : ℝ)⁻¹ ^ 2) * ∫ ω, (∑ j : Fin S, D_rand j ω) ^ 2 ∂P
        ≤ ((S : ℝ)⁻¹ ^ 2) * ((S : ℝ) * (1 / 4)) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = 1 / (4 * (S : ℝ)) := by field_simp [hSpos.ne']
  · have hΔ0 : Δ = 0 := by
      ext ω
      dsimp only [Δ]
      have hfn : feynmanKacBackwardOsc M G i t
          (feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i) f = 0 := by
        ext x; rw [feynmanKacBackwardOsc_def]; exact ite_eq_right hSc
      rw [hfn, measureEval_zero_right, measureEval_zero_right, sub_self, abs_zero, Pi.zero_apply]
    rw [hΔ0]
    exact ⟨isBoundedMeasurable_zero, by simp⟩

/-- Explicit $L^2$ error bound under uniform $m$-step mixing and potential ratios: for any
$1 \le S$, horizon $t$, and $h \in \mathcal{B}_b(E_t)$,
$\mathbb{E}[((\eta_t^S - \eta_t)(h))^2] \le \frac{\mathrm{osc}(h)^2}{4 S}
\left(\frac{2 - \varepsilon \delta^m}{\varepsilon \delta^m}\right)^2
\left(\sum_{i=0}^t (1 - \varepsilon^2 \delta^{m-1})^{\lfloor (t - i) / m \rfloor}\right)^2$. -/
theorem integral_sq_measureEval_sub_feynmanKacFlow_le_uniform {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) {m : ℕ} {ε δ : ℝ}
    (hmix : IsUniformMixing M m ε) (hpot : HasUniformPotentialRatio G δ)
    {S : ℕ} (hS : 1 ≤ S) (t : ℕ) {h : E t → ℝ} (hh : IsBoundedMeasurable h) :
    ∫ ω, (measureEval (feynmanKacParticleEmpirical E S t ω) h -
        measureEval (feynmanKacFlow η₀ M G t) h) ^ 2
        ∂feynmanKacParticleLaw η₀ M G S ≤
      osc h ^ 2 / (4 * (S : ℝ)) * ((2 - ε * δ ^ m) / (ε * δ ^ m)) ^ 2 *
        (∑ i ∈ Finset.range (t + 1), (1 - ε ^ 2 * δ ^ (m - 1)) ^ ((t - i) / m)) ^ 2 := by
  let P := feynmanKacParticleLaw η₀ M G S
  have : IsProbabilityMeasure P := isProbabilityMeasure_feynmanKacParticleLaw hreg S
  by_cases hosc0 : osc h = 0
  · rw [hosc0, zero_pow two_ne_zero, zero_div, zero_mul, zero_mul]
    have hzero : ∀ ω, measureEval (feynmanKacParticleEmpirical E S t ω) h -
        measureEval (feynmanKacFlow η₀ M G t) h = 0 := fun ω ↦ by
      have := isProbabilityMeasure_feynmanKacParticleEmpirical (E := E) hS t ω
      have := isProbabilityMeasure_feynmanKacFlow_aux hreg t
      have hle := abs_measureEval_sub_le_probTvDist_mul_osc
        (feynmanKacParticleEmpirical E S t ω) (feynmanKacFlow η₀ M G t) hh
      rw [hosc0, mul_zero] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    simp_rw [hzero]
    simp
  have hosc_pos : 0 < osc h := lt_of_le_of_ne (osc_nonneg h) (Ne.symm hosc0)
  let f : E t → ℝ := fun x ↦ (osc h)⁻¹ * h x
  have hf_bm : IsBoundedMeasurable f := hh.const_mul (osc h)⁻¹
  have hf_osc1 : MemOscOne f := by
    refine ⟨hf_bm, ?_⟩
    rw [osc_const_mul, abs_of_pos (inv_pos.mpr hosc_pos), inv_mul_cancel₀ hosc_pos.ne']
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  let Cmix : ℝ := (2 - ε * δ ^ m) / (ε * δ ^ m)
  have hεδ : 0 < ε * δ ^ m := mul_pos hmix.2.1 (pow_pos hpot.1 m)
  have hεδ_le1 : ε * δ ^ m ≤ 1 := by
    have h1 := hmix.2.2.1; have h2 : δ ^ m ≤ 1 := pow_le_one₀ hpot.1.le hpot.2.1
    nlinarith [hmix.2.1, pow_nonneg hpot.1.le m]
  have hCmix_nn : 0 ≤ Cmix := div_nonneg (by linarith) hεδ.le
  let a : ℕ → ℝ := fun i ↦ (1 - ε ^ 2 * δ ^ (m - 1)) ^ ((t - i) / m)
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ pow_nonneg (sub_nonneg.mpr (by
    have h1 : ε ^ 2 ≤ 1 := pow_le_one₀ hmix.2.1.le hmix.2.2.1
    have h2 : δ ^ (m - 1) ≤ 1 := pow_le_one₀ hpot.1.le hpot.2.1
    nlinarith [sq_nonneg ε, pow_nonneg hpot.1.le (m - 1)])) _
  let Δ : ℕ → FeynmanKacParticleSpace E S → ℝ := fun i ω ↦
    let μ := feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) i
    |measureEval (feynmanKacParticleEmpirical E S i ω) (feynmanKacBackwardOsc M G i t μ f) -
      measureEval μ (feynmanKacBackwardOsc M G i t μ f)|
  have hΔ_info : ∀ i ∈ Finset.range (t + 1),
      IsBoundedMeasurable (Δ i) ∧ ∫ ω, (Δ i ω) ^ 2 ∂P ≤ 1 / (4 * (S : ℝ)) := fun i hi ↦
    integral_sq_backwardOsc_localError_le hreg hS
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hf_osc1
  have hcs_pair : ∀ i ∈ Finset.range (t + 1), ∀ j ∈ Finset.range (t + 1),
      ∫ ω, Δ i ω * Δ j ω ∂P ≤ 1 / (4 * (S : ℝ)) := fun i hi j hj ↦ by
    have hi_sq := (isBoundedMeasurable_sq (hΔ_info i hi).1).integrable_finite (μ := P)
    have hj_sq := (isBoundedMeasurable_sq (hΔ_info j hj).1).integrable_finite (μ := P)
    have hmono : ∫ ω, Δ i ω * Δ j ω ∂P ≤ ∫ ω, ((Δ i ω) ^ 2 + (Δ j ω) ^ 2) / 2 ∂P :=
      integral_mono (f := fun ω ↦ Δ i ω * Δ j ω) (g := fun ω ↦ ((Δ i ω) ^ 2 + (Δ j ω) ^ 2) / 2)
        ((hΔ_info i hi).1.mul (hΔ_info j hj).1).integrable_finite
        ((hi_sq.add hj_sq).div_const 2) fun ω ↦ by linarith [sq_nonneg (Δ i ω - Δ j ω)]
    have heval : ∫ ω, ((Δ i ω) ^ 2 + (Δ j ω) ^ 2) / 2 ∂P =
        ((∫ ω, (Δ i ω) ^ 2 ∂P) + ∫ ω, (Δ j ω) ^ 2 ∂P) / 2 := by
      rw [integral_div]; exact congrArg (· / 2) (integral_add hi_sq hj_sq)
    linarith [hmono, heval, (hΔ_info i hi).2, (hΔ_info j hj).2]
  have hpt_bound : ∀ ω,
      (measureEval (feynmanKacParticleEmpirical E S t ω) h -
        measureEval (feynmanKacFlow η₀ M G t) h) ^ 2 ≤
      (osc h * Cmix) ^ 2 * (∑ i ∈ Finset.range (t + 1), a i * Δ i ω) ^ 2 := fun ω ↦ by
    have : ∀ s, IsProbabilityMeasure (feynmanKacParticleEmpirical E S s ω) :=
      fun s ↦ isProbabilityMeasure_feynmanKacParticleEmpirical hS s ω
    have := isProbabilityMeasure_feynmanKacFlow_aux hreg t
    have htel := abs_measureEval_sub_feynmanKacFlow_le_sum_backwardOsc_uniform hreg hmix hpot
      (fun s ↦ feynmanKacParticleEmpirical E S s ω) t hf_bm
    have hscale : |measureEval (feynmanKacParticleEmpirical E S t ω) h -
          measureEval (feynmanKacFlow η₀ M G t) h| =
        osc h * |measureEval (feynmanKacParticleEmpirical E S t ω) f -
          measureEval (feynmanKacFlow η₀ M G t) f| := by
      have hh_eq : h = fun x ↦ osc h * f x := by
        ext x; dsimp [f]; rw [← mul_assoc, mul_inv_cancel₀ hosc_pos.ne', one_mul]
      have h1 : measureEval (feynmanKacParticleEmpirical E S t ω) h =
          osc h * measureEval (feynmanKacParticleEmpirical E S t ω) f := by
        conv_lhs => rw [hh_eq, measureEval_const_mul]
      have h2 : measureEval (feynmanKacFlow η₀ M G t) h =
          osc h * measureEval (feynmanKacFlow η₀ M G t) f := by
        conv_lhs => rw [hh_eq, measureEval_const_mul]
      rw [h1, h2, ← mul_sub, abs_mul, abs_of_pos hosc_pos]
    have habs_le : |measureEval (feynmanKacParticleEmpirical E S t ω) h -
          measureEval (feynmanKacFlow η₀ M G t) h| ≤
        (osc h * Cmix) * ∑ i ∈ Finset.range (t + 1), a i * Δ i ω := by
      rw [hscale, mul_assoc]
      exact mul_le_mul_of_nonneg_left htel hosc_pos.le
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    rwa [sq_abs, mul_pow] at hsq
  have hErr_bm : IsBoundedMeasurable (fun ω ↦
      measureEval (feynmanKacParticleEmpirical E S t ω) h -
        measureEval (feynmanKacFlow η₀ M G t) h) := by
    have h1 : Measurable (fun ω ↦ measureEval (feynmanKacParticleEmpirical E S t ω) h) := by
      have hfn : (fun ω ↦ measureEval (feynmanKacParticleEmpirical E S t ω) h) =
          fun ω ↦ (S : ℝ)⁻¹ * ∑ j : Fin S, h (feynmanKacParticle E S t j ω) := by
        ext ω; exact measureEval_feynmanKacParticleEmpirical hS t ω hh.1
      rw [hfn]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ
        fun j _ ↦ hh.1.comp (measurable_feynmanKacParticle S t j))
    exact isBoundedMeasurable_sub_const
      ⟨h1, supNorm h, fun ω ↦ by
        have := isProbabilityMeasure_feynmanKacParticleEmpirical hS t ω
        exact abs_measureEval_le_supNorm _ hh.bddAbove_abs⟩ _
  have hSum_bm : IsBoundedMeasurable (fun ω ↦ ∑ i ∈ Finset.range (t + 1), a i * Δ i ω) := by
    refine ⟨Finset.measurable_sum (Finset.range (t + 1)) fun i hi ↦
      measurable_const.mul (hΔ_info i hi).1.1, ?_⟩
    choose B hB using fun i : Fin (t + 1) ↦ (hΔ_info i.1 (Finset.mem_range.mpr i.2)).1.2
    refine ⟨∑ i : Fin (t + 1), |a i.1| * B i, fun ω ↦ ?_⟩
    dsimp only
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ a i * Δ i ω) (t + 1)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB i ω) (abs_nonneg _)
  have hint_mono := integral_mono (μ := P)
    (isBoundedMeasurable_sq hErr_bm).integrable_finite
    (((isBoundedMeasurable_sq hSum_bm).const_mul ((osc h * Cmix) ^ 2)).integrable_finite)
    hpt_bound
  have hsum_expand : ∫ ω, (∑ i ∈ Finset.range (t + 1), a i * Δ i ω) ^ 2 ∂P ≤
      (1 / (4 * (S : ℝ))) * (∑ i ∈ Finset.range (t + 1), a i) ^ 2 := by
    have hexp : (fun ω ↦ (∑ i ∈ Finset.range (t + 1), a i * Δ i ω) ^ 2) =
        fun ω ↦ ∑ i ∈ Finset.range (t + 1), ∑ j ∈ Finset.range (t + 1),
          (a i * a j) * (Δ i ω * Δ j ω) := by
      ext ω; rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_inner : ∀ i ∈ Finset.range (t + 1),
        Integrable (fun ω ↦ ∑ j ∈ Finset.range (t + 1), (a i * a j) * (Δ i ω * Δ j ω)) P :=
      fun i hi ↦ integrable_finset_sum_aux (Finset.range (t + 1)) _ fun j hj ↦
        (((hΔ_info i hi).1.mul (hΔ_info j hj).1).const_mul (a i * a j)).integrable_finite
    rw [hexp, integral_finsetSum (Finset.range (t + 1)) hint_inner]
    have hle_sum : ∑ i ∈ Finset.range (t + 1),
          ∫ ω, (∑ j ∈ Finset.range (t + 1), (a i * a j) * (Δ i ω * Δ j ω)) ∂P ≤
        ∑ i ∈ Finset.range (t + 1), ∑ j ∈ Finset.range (t + 1),
          (a i * a j) * (1 / (4 * (S : ℝ))) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [integral_finsetSum (Finset.range (t + 1))
        (f := fun j ω ↦ (a i * a j) * (Δ i ω * Δ j ω)) fun j hj ↦
          (((hΔ_info i hi).1.mul (hΔ_info j hj).1).const_mul (a i * a j)).integrable_finite]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hcs_pair i hi j hj) (mul_nonneg (ha_nn i) (ha_nn j))
    refine hle_sum.trans_eq ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine hint_mono.trans ?_
  change ∫ ω, (osc h * Cmix) ^ 2 * (∑ i ∈ Finset.range (t + 1), a i * Δ i ω) ^ 2 ∂P ≤ _
  rw [integral_const_mul]
  calc (osc h * Cmix) ^ 2 * ∫ ω, (∑ i ∈ Finset.range (t + 1), a i * Δ i ω) ^ 2 ∂P
      ≤ (osc h * Cmix) ^ 2 * ((1 / (4 * (S : ℝ))) * (∑ i ∈ Finset.range (t + 1), a i) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_expand (sq_nonneg _)
    _ = osc h ^ 2 / (4 * (S : ℝ)) * Cmix ^ 2 * (∑ i ∈ Finset.range (t + 1), a i) ^ 2 := by ring

/-- Bounded measurability of $\omega \mapsto \eta_t^S(\omega)(h)$ when $1 \le S$. -/
lemma isBoundedMeasurable_measureEval_feynmanKacParticleEmpirical {S : ℕ} (hS : 1 ≤ S)
    (t : ℕ) {h : E t → ℝ} (hh : IsBoundedMeasurable h) :
    IsBoundedMeasurable (fun ω ↦ measureEval (feynmanKacParticleEmpirical E S t ω) h) := by
  have hfn : (fun ω ↦ measureEval (feynmanKacParticleEmpirical E S t ω) h) =
      fun ω ↦ (S : ℝ)⁻¹ * ∑ j : Fin S, h (feynmanKacParticle E S t j ω) := by
    ext ω; exact measureEval_feynmanKacParticleEmpirical hS t ω hh.1
  have hm : Measurable (fun ω ↦ measureEval (feynmanKacParticleEmpirical E S t ω) h) := by
    rw [hfn]
    exact measurable_const.mul
      (Finset.measurable_sum Finset.univ fun j _ ↦ hh.1.comp (measurable_feynmanKacParticle S t j))
  refine ⟨hm, supNorm h, fun ω ↦ ?_⟩
  have := isProbabilityMeasure_feynmanKacParticleEmpirical (E := E) hS t ω
  exact abs_measureEval_le_supNorm _ hh.bddAbove_abs

private alias isBoundedMeasurable_measureEval_empirical :=
  isBoundedMeasurable_measureEval_feynmanKacParticleEmpirical

private lemma tendsto_div_of_sq_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {A Z : ∀ n, Ω n → ℝ}
    {z₀ B : ℝ} (hz₀ : 0 < z₀) (hB : 0 ≤ B)
    (hA_bm : ∀ᶠ n in atTop, IsBoundedMeasurable (A n))
    (hZ_bm : ∀ᶠ n in atTop, IsBoundedMeasurable (Z n))
    (hZ_pos : ∀ᶠ n in atTop, ∀ ω, 0 < Z n ω)
    (hratio_bdd : ∀ᶠ n in atTop, ∀ ω, |A n ω / Z n ω| ≤ B)
    (hA_l2 : Tendsto (fun n ↦ ∫ ω, (A n ω) ^ 2 ∂P n) atTop (𝓝 0))
    (hZ_l2 : Tendsto (fun n ↦ ∫ ω, (Z n ω - z₀) ^ 2 ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, (A n ω / Z n ω) ^ 2 ∂P n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ (2 / z₀) ^ 2 * ∫ ω, (A n ω) ^ 2 ∂P n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hA_l2.const_mul ((2 / z₀) ^ 2)
  have h2 : Tendsto (fun n ↦ (2 * B / z₀) ^ 2 * ∫ ω, (Z n ω - z₀) ^ 2 ∂P n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hZ_l2.const_mul ((2 * B / z₀) ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    (by simpa only [add_zero] using h1.add h2)
  filter_upwards [hA_bm, hZ_bm, hZ_pos, hratio_bdd] with n hAb hZb hZp hrb
  have hpt : ∀ ω, (A n ω / Z n ω) ^ 2 ≤
      (2 / z₀) ^ 2 * (A n ω) ^ 2 + (2 * B / z₀) ^ 2 * (Z n ω - z₀) ^ 2 := fun ω ↦ by
    by_cases hhi : z₀ / 2 ≤ Z n ω
    · have hinv : (Z n ω)⁻¹ ≤ 2 / z₀ := by
        rwa [inv_le_comm₀ (hZp ω) (div_pos two_pos hz₀), inv_div]
      have hle : |A n ω / Z n ω| ≤ (2 / z₀) * |A n ω| := by
        rw [abs_div, abs_of_pos (hZp ω), div_eq_mul_inv, mul_comm |A n ω|]
        exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [sq_abs, mul_pow, sq_abs] at hsq
      linarith [show 0 ≤ (2 * B / z₀) ^ 2 * (Z n ω - z₀) ^ 2 by positivity]
    · have habs : z₀ / 2 ≤ |Z n ω - z₀| := by
        rw [abs_sub_comm]; exact (by linarith : z₀ / 2 ≤ z₀ - Z n ω).trans (le_abs_self _)
      have h1_le : 1 ≤ (2 / z₀) * |Z n ω - z₀| :=
        (by field_simp [hz₀.ne'] : (1 : ℝ) = (2 / z₀) * (z₀ / 2)).trans_le
          (mul_le_mul_of_nonneg_left habs (by positivity))
      have hle : |A n ω / Z n ω| ≤ (2 * B / z₀) * |Z n ω - z₀| := by
        calc |A n ω / Z n ω| ≤ B * 1 := by simpa using hrb ω
          _ ≤ B * ((2 / z₀) * |Z n ω - z₀|) := mul_le_mul_of_nonneg_left h1_le hB
          _ = (2 * B / z₀) * |Z n ω - z₀| := by ring
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [sq_abs, mul_pow, sq_abs] at hsq
      linarith [show 0 ≤ (2 / z₀) ^ 2 * (A n ω) ^ 2 by positivity]
  have hA2_int := (isBoundedMeasurable_sq hAb).integrable_finite (μ := P n)
  have hZ2_int := (isBoundedMeasurable_sq (isBoundedMeasurable_sub_const hZb z₀))
    |>.integrable_finite (μ := P n)
  refine (integral_mono (isBoundedMeasurable_sq ⟨hAb.1.div hZb.1, B, hrb⟩).integrable_finite
    ((hA2_int.const_mul _).add (hZ2_int.const_mul _)) hpt).trans_eq ?_
  change ∫ ω, (2 / z₀) ^ 2 * A n ω ^ 2 + (2 * B / z₀) ^ 2 * (Z n ω - z₀) ^ 2 ∂P n = _
  rw [integral_add (hA2_int.const_mul _) (hZ2_int.const_mul _),
    integral_const_mul, integral_const_mul]

/-- $L^2$ law of large numbers for multinomial Feynman–Kac empirical prediction measures: under
`IsRegularFeynmanKac η₀ M G` (with no mixing or lower-potential-bound assumptions), for every
generation $t \in \mathbb{N}$ and $h \in \mathcal{B}_b(E_t)$,
$\mathbb{E}[((\eta_t^S - \eta_t)(h))^2] \to 0$ as $S \to \infty$. -/
theorem tendsto_integral_sq_measureEval_feynmanKacParticleEmpirical {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) :
    ∀ (t : ℕ) {h : E t → ℝ}, IsBoundedMeasurable h →
      Tendsto (fun S ↦ ∫ ω, (measureEval (feynmanKacParticleEmpirical E S t ω) h -
          measureEval (feynmanKacFlow η₀ M G t) h) ^ 2 ∂feynmanKacParticleLaw η₀ M G S)
        atTop (𝓝 0)
  | 0, h, hh => by
      have hinv : Tendsto (fun S : ℕ ↦ osc h ^ 2 / 4 * (S : ℝ)⁻¹) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = osc h ^ 2 / 4 * 0 by ring]
        exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (osc h ^ 2 / 4)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        ?_ hinv
      filter_upwards [eventually_ge_atTop 1] with S hS
      refine (integral_sq_feynmanKacParticleLocalError hreg hS 0 hh).2.trans_eq ?_
      ring
  | t + 1, h, hh => by
      have : ∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) :=
        fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw hreg S
      have := hreg.2.1 t
      have := isProbabilityMeasure_feynmanKacFlow_aux hreg t
      have := isProbabilityMeasure_feynmanKacFlow_aux hreg (t + 1)
      have hloc : Tendsto (fun S ↦ ∫ ω,
          (measureEval (feynmanKacParticleEmpirical E S (t + 1) ω) h -
            measureEval (feynmanKacPredRef η₀ M G
              (fun s ↦ feynmanKacParticleEmpirical E S s ω) (t + 1)) h) ^ 2
            ∂feynmanKacParticleLaw η₀ M G S) atTop (𝓝 0) := by
        have hinv : Tendsto (fun S : ℕ ↦ osc h ^ 2 / 4 * (S : ℝ)⁻¹) atTop (𝓝 0) := by
          rw [show (0 : ℝ) = osc h ^ 2 / 4 * 0 by ring]
          exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
            (osc h ^ 2 / 4)
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          ?_ hinv
        filter_upwards [eventually_ge_atTop 1] with S hS
        refine (integral_sq_feynmanKacParticleLocalError hreg hS (t + 1) hh).2.trans_eq ?_
        ring
      let c_lim : ℝ := measureEval (feynmanKacFlow η₀ M G (t + 1)) h
      let φ : E t → ℝ := fun x ↦ G t x * (kernelMarkovOp (M t) h x - c_lim)
      have hφ_bm : IsBoundedMeasurable φ :=
        (hreg.2.2.1 t).mul
          (isBoundedMeasurable_sub_const (isBoundedMeasurable_kernelMarkovOp (M t) hh) c_lim)
      let z₀ : ℝ := measureEval (feynmanKacFlow η₀ M G t) (G t)
      have hz₀_pos : 0 < z₀ := measureEval_pos_of_pos_aux (hreg.2.2.1 t) (hreg.2.2.2 t)
      have hφ_zero : measureEval (feynmanKacFlow η₀ M G t) φ = 0 := by
        have : IsProbabilityMeasure (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) :=
          isProbabilityMeasure_boltzmannGibbs (fun x ↦ (hreg.2.2.2 t x).le)
            (hreg.2.2.1 t).integrable_finite hz₀_pos
        have hstep_eq : c_lim = measureEval
            (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) (kernelMarkovOp (M t) h) := by
          change measureEval (feynmanKacFlow η₀ M G (t + 1)) h = _
          rw [feynmanKacFlow_succ, feynmanKacStep_def, measureEval_bind hh.integrable_finite]
        dsimp [φ]
        rw [hstep_eq]
        exact measureEval_mul_sub_measureEval_boltzmannGibbs_eq_zero (hreg.2.2.1 t)
          (fun x ↦ (hreg.2.2.2 t x).le) hz₀_pos (isBoundedMeasurable_kernelMarkovOp (M t) hh)
      let A : ∀ S, FeynmanKacParticleSpace E S → ℝ :=
        fun S ω ↦ measureEval (feynmanKacParticleEmpirical E S t ω) φ
      let Z : ∀ S, FeynmanKacParticleSpace E S → ℝ :=
        fun S ω ↦ measureEval (feynmanKacParticleEmpirical E S t ω) (G t)
      have hA_l2 : Tendsto (fun S ↦ ∫ ω, (A S ω) ^ 2 ∂feynmanKacParticleLaw η₀ M G S)
          atTop (𝓝 0) := by
        have ihφ := tendsto_integral_sq_measureEval_feynmanKacParticleEmpirical hreg t hφ_bm
        simpa only [A, hφ_zero, sub_zero] using ihφ
      have hZ_l2 : Tendsto (fun S ↦ ∫ ω, (Z S ω - z₀) ^ 2 ∂feynmanKacParticleLaw η₀ M G S)
          atTop (𝓝 0) :=
        tendsto_integral_sq_measureEval_feynmanKacParticleEmpirical hreg t (hreg.2.2.1 t)
      have hstep_S_eq : ∀ {S : ℕ}, 1 ≤ S → ∀ ω,
          A S ω / Z S ω =
            measureEval (feynmanKacPredRef η₀ M G
              (fun s ↦ feynmanKacParticleEmpirical E S s ω) (t + 1)) h - c_lim := by
        intro S hS ω
        have := isProbabilityMeasure_feynmanKacParticleEmpirical (E := E) hS t ω
        have := isProbabilityMeasure_feynmanKacParticleWeighted hreg hS t ω
        have hZp : 0 < Z S ω := measureEval_pos_of_pos_aux (hreg.2.2.1 t) (hreg.2.2.2 t)
        rw [feynmanKacPredRef_succ, feynmanKacStep_def, ← feynmanKacParticleWeighted_def,
          measureEval_bind hh.integrable_finite, feynmanKacParticleWeighted_def,
          measureEval_boltzmannGibbs (hreg.2.2.1 t).1 (fun x ↦ (hreg.2.2.2 t x).le) hZp]
        have hfn : φ = fun x ↦ G t x * kernelMarkovOp (M t) h x - c_lim * G t x := by
          ext x; dsimp [φ]; ring
        have hsub_eval := measureEval_sub (μ := feynmanKacParticleEmpirical E S t ω)
          (f := fun x ↦ G t x * kernelMarkovOp (M t) h x)
          (g := fun x ↦ c_lim * G t x)
          ((hreg.2.2.1 t).mul (isBoundedMeasurable_kernelMarkovOp (M t) hh)).integrable_finite
          ((hreg.2.2.1 t).const_mul c_lim).integrable_finite
        dsimp only [A, Z] at hZp ⊢
        rw [hfn, hsub_eval, measureEval_const_mul]
        field_simp [hZp.ne']
      have hprop : Tendsto (fun S ↦ ∫ ω, (A S ω / Z S ω) ^ 2 ∂feynmanKacParticleLaw η₀ M G S)
          atTop (𝓝 0) := by
        refine tendsto_div_of_sq_tendsto (B := 2 * supNorm h) hz₀_pos
          (mul_nonneg zero_le_two (supNorm_nonneg h))
          (by filter_upwards [eventually_ge_atTop 1] with S hS
              exact isBoundedMeasurable_measureEval_empirical hS t hφ_bm)
          (by filter_upwards [eventually_ge_atTop 1] with S hS
              exact isBoundedMeasurable_measureEval_empirical hS t (hreg.2.2.1 t))
          (by filter_upwards [eventually_ge_atTop 1] with S hS ω
              have := isProbabilityMeasure_feynmanKacParticleEmpirical (E := E) hS t ω
              exact measureEval_pos_of_pos_aux (hreg.2.2.1 t) (hreg.2.2.2 t))
          ?_ hA_l2 hZ_l2
        filter_upwards [eventually_ge_atTop 1] with S hS ω
        rw [hstep_S_eq hS ω]
        have := isProbabilityMeasure_predRef_empirical hreg hS (t + 1) ω
        have hb1 := abs_measureEval_le_supNorm
          (feynmanKacPredRef η₀ M G (fun s ↦ feynmanKacParticleEmpirical E S s ω) (t + 1))
          hh.bddAbove_abs
        have hb2 : |c_lim| ≤ supNorm h :=
          abs_measureEval_le_supNorm (feynmanKacFlow η₀ M G (t + 1)) hh.bddAbove_abs
        exact (abs_sub _ _).trans (by linarith)
      have hcomb : Tendsto (fun S ↦
          2 * (∫ ω, (measureEval (feynmanKacParticleEmpirical E S (t + 1) ω) h -
              measureEval (feynmanKacPredRef η₀ M G
                (fun s ↦ feynmanKacParticleEmpirical E S s ω) (t + 1)) h) ^ 2
              ∂feynmanKacParticleLaw η₀ M G S) +
            2 * ∫ ω, (A S ω / Z S ω) ^ 2 ∂feynmanKacParticleLaw η₀ M G S) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using (hloc.const_mul 2).add (hprop.const_mul 2)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        ?_ hcomb
      filter_upwards [eventually_ge_atTop 1] with S hS
      let P := feynmanKacParticleLaw η₀ M G S
      let L1 : FeynmanKacParticleSpace E S → ℝ := fun ω ↦
        measureEval (feynmanKacParticleEmpirical E S (t + 1) ω) h -
          measureEval (feynmanKacPredRef η₀ M G
            (fun s ↦ feynmanKacParticleEmpirical E S s ω) (t + 1)) h
      have hpt : ∀ ω,
          (measureEval (feynmanKacParticleEmpirical E S (t + 1) ω) h - c_lim) ^ 2 ≤
          2 * (L1 ω) ^ 2 + 2 * (A S ω / Z S ω) ^ 2 := fun ω ↦ by
        have hsum_id : measureEval (feynmanKacParticleEmpirical E S (t + 1) ω) h - c_lim =
            L1 ω + A S ω / Z S ω := by
          dsimp only [L1]; rw [hstep_S_eq hS ω]; ring
        rw [hsum_id]
        linarith [sq_nonneg (L1 ω - A S ω / Z S ω)]
      have htot_bm : IsBoundedMeasurable
          (fun ω ↦ measureEval (feynmanKacParticleEmpirical E S (t + 1) ω) h - c_lim) :=
        isBoundedMeasurable_sub_const (isBoundedMeasurable_measureEval_empirical hS (t + 1) hh)
          c_lim
      have hpred_bm : IsBoundedMeasurable (fun ω ↦
          measureEval (feynmanKacPredRef η₀ M G
            (fun s ↦ feynmanKacParticleEmpirical E S s ω) (t + 1)) h) :=
        ⟨(measurable_measureEval_predRef hreg hS (t + 1) hh ((t + 1) * S) le_rfl).mono
            ((feynmanKacParticleFiltration E S).le _) le_rfl, supNorm h, fun ω ↦ by
          have := isProbabilityMeasure_predRef_empirical hreg hS (t + 1) ω
          exact abs_measureEval_le_supNorm _ hh.bddAbove_abs⟩
      have hL1_bm : IsBoundedMeasurable L1 :=
        (isBoundedMeasurable_measureEval_empirical hS (t + 1) hh).sub hpred_bm
      have hAZ_bm : IsBoundedMeasurable (fun ω ↦ A S ω / Z S ω) := by
        have hfn : (fun ω ↦ A S ω / Z S ω) = fun ω ↦
            measureEval (feynmanKacPredRef η₀ M G
              (fun s ↦ feynmanKacParticleEmpirical E S s ω) (t + 1)) h - c_lim :=
          funext (hstep_S_eq hS)
        rw [hfn]; exact isBoundedMeasurable_sub_const hpred_bm c_lim
      have hL1_2 := (isBoundedMeasurable_sq hL1_bm).integrable_finite (μ := P)
      have hAZ_2 := (isBoundedMeasurable_sq hAZ_bm).integrable_finite (μ := P)
      refine (integral_mono (isBoundedMeasurable_sq htot_bm).integrable_finite
        ((hL1_2.const_mul 2).add (hAZ_2.const_mul 2)) hpt).trans_eq ?_
      change ∫ ω, 2 * L1 ω ^ 2 + 2 * (A S ω / Z S ω) ^ 2 ∂P = _
      rw [integral_add (hL1_2.const_mul 2) (hAZ_2.const_mul 2),
        integral_const_mul, integral_const_mul]

private lemma tendsto_measureReal_abs_ge_of_l2 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → ℝ}
    (hX_bm : ∀ᶠ n in atTop, IsBoundedMeasurable (X n))
    (hX_l2 : Tendsto (fun n ↦ ∫ ω, (X n ω) ^ 2 ∂P n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X n ω|}) atTop (𝓝 0) := by
  have hscaled : Tendsto (fun n ↦ (ε ^ 2)⁻¹ * ∫ ω, (X n ω) ^ 2 ∂P n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hX_l2.const_mul (ε ^ 2)⁻¹
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hscaled
  filter_upwards [hX_bm] with n hXn
  have hX2_int := (isBoundedMeasurable_sq hXn).integrable_finite (μ := P n)
  have hAm : MeasurableSet {ω | ε ≤ |X n ω|} := measurableSet_le measurable_const hXn.1.norm
  refine (le_inv_mul_iff₀ (sq_pos_of_pos hε)).mpr ?_
  calc ε ^ 2 * (P n).real {ω | ε ≤ |X n ω|}
      = ∫ _ in {ω | ε ≤ |X n ω|}, ε ^ 2 ∂P n := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in {ω | ε ≤ |X n ω|}, (X n ω) ^ 2 ∂P n :=
        setIntegral_mono_on (integrable_const _) hX2_int.integrableOn hAm fun ω hω ↦ by
          have := pow_le_pow_left₀ hε.le hω 2; rwa [sq_abs] at this
    _ ≤ ∫ ω, (X n ω) ^ 2 ∂P n := setIntegral_le_integral hX2_int (.of_forall fun _ ↦ sq_nonneg _)

/-- Convergence in probability of the empirical prediction integrals $\eta_t^S(h) \to \eta_t(h)$ as
$S \to \infty$ under `IsRegularFeynmanKac η₀ M G`. -/
theorem tendsto_measureReal_abs_measureEval_feynmanKacParticleEmpirical_sub_ge
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) {h : E t → ℝ} (hh : IsBoundedMeasurable h)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun S ↦ (feynmanKacParticleLaw η₀ M G S).real
        {ω | ε ≤ |measureEval (feynmanKacParticleEmpirical E S t ω) h -
          measureEval (feynmanKacFlow η₀ M G t) h|})
      atTop (𝓝 0) := by
  have : ∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) :=
    fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw hreg S
  refine tendsto_measureReal_abs_ge_of_l2 ?_
    (tendsto_integral_sq_measureEval_feynmanKacParticleEmpirical hreg t hh) hε
  filter_upwards [eventually_ge_atTop 1] with S hS
  exact isBoundedMeasurable_sub_const (isBoundedMeasurable_measureEval_empirical hS t hh) _

/-- $L^2$ law of large numbers for Boltzmann–Gibbs updated empirical measures: under
`IsRegularFeynmanKac η₀ M G`, for every generation $t \in \mathbb{N}$ and
$h \in \mathcal{B}_b(E_t)$, $\mathbb{E}[((\Psi_{G_t}(\eta_t^S) - \Psi_{G_t}(\eta_t))(h))^2] \to 0$
as $S \to \infty$. -/
theorem tendsto_integral_sq_measureEval_feynmanKacParticleWeighted {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) {h : E t → ℝ} (hh : IsBoundedMeasurable h) :
    Tendsto (fun S ↦ ∫ ω, (measureEval (feynmanKacParticleWeighted E G S t ω) h -
        measureEval (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) h) ^ 2
        ∂feynmanKacParticleLaw η₀ M G S)
      atTop (𝓝 0) := by
  have : ∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) :=
    fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw hreg S
  have := isProbabilityMeasure_feynmanKacFlow_aux hreg t
  have hz₀_pos : 0 < measureEval (feynmanKacFlow η₀ M G t) (G t) :=
    measureEval_pos_of_pos_aux (hreg.2.2.1 t) (hreg.2.2.2 t)
  have : IsProbabilityMeasure (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) :=
    isProbabilityMeasure_boltzmannGibbs (fun x ↦ (hreg.2.2.2 t x).le)
      (hreg.2.2.1 t).integrable_finite hz₀_pos
  let c_lim : ℝ := measureEval (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) h
  let φ : E t → ℝ := fun x ↦ G t x * (h x - c_lim)
  have hφ_bm : IsBoundedMeasurable φ := (hreg.2.2.1 t).mul (isBoundedMeasurable_sub_const hh c_lim)
  have hφ_zero : measureEval (feynmanKacFlow η₀ M G t) φ = 0 :=
    measureEval_mul_sub_measureEval_boltzmannGibbs_eq_zero (hreg.2.2.1 t)
      (fun x ↦ (hreg.2.2.2 t x).le) hz₀_pos hh
  let A : ∀ S, FeynmanKacParticleSpace E S → ℝ :=
    fun S ω ↦ measureEval (feynmanKacParticleEmpirical E S t ω) φ
  let Z : ∀ S, FeynmanKacParticleSpace E S → ℝ :=
    fun S ω ↦ measureEval (feynmanKacParticleEmpirical E S t ω) (G t)
  have hA_l2 : Tendsto (fun S ↦ ∫ ω, (A S ω) ^ 2 ∂feynmanKacParticleLaw η₀ M G S) atTop (𝓝 0) := by
    simpa only [A, hφ_zero, sub_zero] using
      tendsto_integral_sq_measureEval_feynmanKacParticleEmpirical hreg t hφ_bm
  have hZ_l2 := tendsto_integral_sq_measureEval_feynmanKacParticleEmpirical hreg t (hreg.2.2.1 t)
  have hw_eq : ∀ {S : ℕ}, 1 ≤ S → ∀ ω,
      A S ω / Z S ω = measureEval (feynmanKacParticleWeighted E G S t ω) h - c_lim := by
    intro S hS ω
    have := isProbabilityMeasure_feynmanKacParticleEmpirical (E := E) hS t ω
    have hZp : 0 < Z S ω := measureEval_pos_of_pos_aux (hreg.2.2.1 t) (hreg.2.2.2 t)
    rw [feynmanKacParticleWeighted_def,
      measureEval_boltzmannGibbs (hreg.2.2.1 t).1 (fun x ↦ (hreg.2.2.2 t x).le) hZp]
    have hfn : φ = fun x ↦ G t x * h x - c_lim * G t x := by ext x; dsimp [φ]; ring
    have hsub_eval := measureEval_sub (μ := feynmanKacParticleEmpirical E S t ω)
      (f := fun x ↦ G t x * h x) (g := fun x ↦ c_lim * G t x)
      ((hreg.2.2.1 t).mul hh).integrable_finite ((hreg.2.2.1 t).const_mul c_lim).integrable_finite
    dsimp only [A, Z] at hZp ⊢
    rw [hfn, hsub_eval, measureEval_const_mul]
    field_simp [hZp.ne']
  have hdiv := tendsto_div_of_sq_tendsto (B := 2 * supNorm h) hz₀_pos
    (mul_nonneg zero_le_two (supNorm_nonneg h))
    (by filter_upwards [eventually_ge_atTop 1] with S hS
        exact isBoundedMeasurable_measureEval_empirical hS t hφ_bm)
    (by filter_upwards [eventually_ge_atTop 1] with S hS
        exact isBoundedMeasurable_measureEval_empirical hS t (hreg.2.2.1 t))
    (by filter_upwards [eventually_ge_atTop 1] with S hS ω
        have := isProbabilityMeasure_feynmanKacParticleEmpirical (E := E) hS t ω
        exact measureEval_pos_of_pos_aux (hreg.2.2.1 t) (hreg.2.2.2 t))
    (by filter_upwards [eventually_ge_atTop 1] with S hS ω
        have := isProbabilityMeasure_feynmanKacParticleWeighted hreg hS t ω
        rw [hw_eq hS ω]
        have hb1 := abs_measureEval_le_supNorm
          (feynmanKacParticleWeighted E G S t ω) hh.bddAbove_abs
        have hb2 : |c_lim| ≤ supNorm h :=
          abs_measureEval_le_supNorm
            (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) hh.bddAbove_abs
        exact (abs_sub _ _).trans (by linarith))
    hA_l2 hZ_l2
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with S hS
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [hw_eq hS ω]

/-- Convergence in probability of the Boltzmann–Gibbs updated empirical integrals
$\Psi_{G_t}(\eta_t^S)(h) \to \Psi_{G_t}(\eta_t)(h)$ as $S \to \infty$. -/
theorem tendsto_measureReal_abs_measureEval_feynmanKacParticleWeighted_sub_ge
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) {h : E t → ℝ} (hh : IsBoundedMeasurable h)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun S ↦ (feynmanKacParticleLaw η₀ M G S).real
        {ω | ε ≤ |measureEval (feynmanKacParticleWeighted E G S t ω) h -
          measureEval (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) h|})
      atTop (𝓝 0) := by
  have : ∀ S, IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) :=
    fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw hreg S
  refine tendsto_measureReal_abs_ge_of_l2 ?_
    (tendsto_integral_sq_measureEval_feynmanKacParticleWeighted hreg t hh) hε
  filter_upwards [eventually_ge_atTop 1] with S hS
  have := isProbabilityMeasure_feynmanKacFlow_aux hreg t
  have hz₀_pos : 0 < measureEval (feynmanKacFlow η₀ M G t) (G t) :=
    measureEval_pos_of_pos_aux (hreg.2.2.1 t) (hreg.2.2.2 t)
  have : IsProbabilityMeasure (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) :=
    isProbabilityMeasure_boltzmannGibbs (fun x ↦ (hreg.2.2.2 t x).le)
      (hreg.2.2.1 t).integrable_finite hz₀_pos
  have hX_meas : Measurable (fun ω ↦ measureEval (feynmanKacParticleWeighted E G S t ω) h -
      measureEval (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) h) := by
    have hfn : (fun ω ↦ measureEval (feynmanKacParticleWeighted E G S t ω) h) = fun ω ↦
        measureEval (feynmanKacParticleEmpirical E S t ω) (fun x ↦ G t x * h x) /
          measureEval (feynmanKacParticleEmpirical E S t ω) (G t) := by
      ext ω
      have := isProbabilityMeasure_feynmanKacParticleEmpirical (E := E) hS t ω
      rw [feynmanKacParticleWeighted_def, measureEval_boltzmannGibbs (hreg.2.2.1 t).1
        (fun x ↦ (hreg.2.2.2 t x).le) (measureEval_pos_of_pos_aux (hreg.2.2.1 t) (hreg.2.2.2 t))]
    refine Measurable.sub ?_ measurable_const
    rw [hfn]
    exact (isBoundedMeasurable_measureEval_empirical hS t ((hreg.2.2.1 t).mul hh)).1.div
      (isBoundedMeasurable_measureEval_empirical hS t (hreg.2.2.1 t)).1
  refine ⟨hX_meas, 2 * supNorm h, fun ω ↦ ?_⟩
  have := isProbabilityMeasure_feynmanKacParticleWeighted hreg hS t ω
  have hb1 := abs_measureEval_le_supNorm (feynmanKacParticleWeighted E G S t ω) hh.bddAbove_abs
  have hb2 := abs_measureEval_le_supNorm
    (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) hh.bddAbove_abs
  exact (abs_sub _ _).trans (by linarith)

end MartingaleMomentsAndLLN

end ProbabilityTheory
