module

public import PaperLib.Statistics.Nonparametric.Conformal.Quantile
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import TauCeti.Probability.Exchangeability.IID

/-!
# Full Conformal Prediction, Split Conformal Prediction, and Signed-Residual Calibration

This module develops finite-sample distribution-free conformal prediction in general
pseudo-metric response spaces on top of `PaperLib.Statistics.Nonparametric.Conformal.Quantile`:
full conformal prediction under symmetric regression algorithms, split conformal ball prediction
via the `WithTop ℝ` conformalized quantile, conformalized signed-residual local radius calibration
for heteroscedastic prediction balls, and the exact coverage formula and sharp Uniform(0, 1)
under-coverage counterexample for uninflated split empirical quantiles.

## Main declarations

- `ProbabilityTheory.fullConformalScores`, `ProbabilityTheory.fullConformalSet`,
  `ProbabilityTheory.fullConformal_coverage`,
  `ProbabilityTheory.fullConformal_coverage_le_of_ae_ne`,
  `ProbabilityTheory.fullConformal_coverage_real`: full conformal prediction in general
  pseudo-metric response spaces and its scalar i.i.d. specialization.
- `ProbabilityTheory.splitConformalQuantile`,
  `ProbabilityTheory.le_fintypeEmpiricalQuantile_snoc_iff_le_splitConformalQuantile`,
  `ProbabilityTheory.splitConformal_coverage`,
  `ProbabilityTheory.splitConformal_coverage_eq_of_ae_ne`,
  `ProbabilityTheory.splitConformal_coverage_le_of_ae_ne`,
  `ProbabilityTheory.metricSplitConformalSet`,
  `ProbabilityTheory.metricSplitConformalSet_eq_closedBall`,
  `ProbabilityTheory.metricSplitConformalSet_eq_univ`,
  `ProbabilityTheory.metricSplitConformalSet_coverage`,
  `ProbabilityTheory.splitConformalBall_coverage`,
  `ProbabilityTheory.splitConformalBall_coverage_le_of_ae_ne`,
  `ProbabilityTheory.splitConformalBall_coverage_of_indepFun`: conformalized split quantile in
  `WithTop ℝ`, exact equivalence with the augmented empirical quantile, and conditional and
  unconditional split conformal ball coverage bounds.
- `ProbabilityTheory.conformalizedRadiusSet`,
  `ProbabilityTheory.conformalizedRadiusSet_eq_closedBall`,
  `ProbabilityTheory.conformalizedRadiusSet_coverage`,
  `ProbabilityTheory.conformalizedRadius_coverage`,
  `ProbabilityTheory.conformalizedRadius_coverage_of_indepFun`: signed-residual calibration of a
  preliminary local radius function with finite-sample distribution-free marginal coverage.
- `ProbabilityTheory.uninflated_split_coverage_ge`,
  `ProbabilityTheory.uninflated_split_coverage_eq_of_ae_ne`,
  `ProbabilityTheory.uninflated_split_coverage_uniform_fin3`,
  `ProbabilityTheory.exists_uninflated_split_coverage_lt`: finite-sample coverage bound for the
  uninflated empirical quantile and a sharp i.i.d. uniform counterexample attaining coverage
  `1 / 3 < 1 - 1 / 2` at `n₂ = 2`, `α = 1 / 2`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Full Conformal Prediction -/

section FullConformal

variable {𝒳 𝒴 : Type*} [PseudoMetricSpace 𝒴] {n : ℕ}

/-- Full conformal residual scores for a regression algorithm
$A : (\mathrm{Fin}(n + 1) \to \mathcal{X} \times \mathcal{Y}) \to \mathcal{X} \to \mathcal{Y}$
fitted to the augmented sample $(D_0, \dots, D_{n - 1}, (x, y))$. -/
def fullConformalScores (A : (Fin (n + 1) → 𝒳 × 𝒴) → 𝒳 → 𝒴)
    (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) : Fin (n + 1) → ℝ :=
  fun i ↦
    let z : Fin (n + 1) → 𝒳 × 𝒴 := Fin.snoc D (x, y)
    dist (z i).2 (A z (z i).1)

/-- Unfolding identity for `fullConformalScores`. -/
lemma fullConformalScores_def (A : (Fin (n + 1) → 𝒳 × 𝒴) → 𝒳 → 𝒴)
    (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    fullConformalScores A D x y =
      fun i ↦ dist (Fin.snoc (α := fun _ ↦ 𝒳 × 𝒴) D (x, y) i).2
        (A (Fin.snoc D (x, y)) (Fin.snoc (α := fun _ ↦ 𝒳 × 𝒴) D (x, y) i).1) :=
  rfl

/-- Pointwise evaluation of `fullConformalScores`. -/
@[simp, grind =]
lemma fullConformalScores_apply (A : (Fin (n + 1) → 𝒳 × 𝒴) → 𝒳 → 𝒴)
    (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) (i : Fin (n + 1)) :
    fullConformalScores A D x y i =
      dist (Fin.snoc (α := fun _ ↦ 𝒳 × 𝒴) D (x, y) i).2
        (A (Fin.snoc D (x, y)) (Fin.snoc (α := fun _ ↦ 𝒳 × 𝒴) D (x, y) i).1) :=
  rfl

/-- Evaluation of `fullConformalScores` on a training index `i.castSucc`. -/
@[grind =]
lemma fullConformalScores_castSucc (A : (Fin (n + 1) → 𝒳 × 𝒴) → 𝒳 → 𝒴)
    (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) (i : Fin n) :
    fullConformalScores A D x y i.castSucc = dist (D i).2 (A (Fin.snoc D (x, y)) (D i).1) := by
  simp [fullConformalScores_apply]

/-- Evaluation of `fullConformalScores` at the candidate test index `Fin.last n`. -/
@[grind =]
lemma fullConformalScores_last (A : (Fin (n + 1) → 𝒳 × 𝒴) → 𝒳 → 𝒴)
    (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    fullConformalScores A D x y (Fin.last n) = dist y (A (Fin.snoc D (x, y)) x) := by
  simp [fullConformalScores_apply]

/-- For scalar real responses $\mathcal{Y} = \mathbb{R}$, `fullConformalScores` reduces to
absolute residuals $|y_i - \widetilde{m}^y(x_i)|$. -/
lemma fullConformalScores_real_apply (A : (Fin (n + 1) → 𝒳 × ℝ) → 𝒳 → ℝ)
    (D : Fin n → 𝒳 × ℝ) (x : 𝒳) (y : ℝ) (i : Fin (n + 1)) :
    fullConformalScores A D x y i =
      |(Fin.snoc (α := fun _ ↦ 𝒳 × ℝ) D (x, y) i).2 -
        A (Fin.snoc D (x, y)) (Fin.snoc (α := fun _ ↦ 𝒳 × ℝ) D (x, y) i).1| := by
  rw [fullConformalScores_apply, Real.dist_eq]

/-- Full conformal prediction set at miscoverage level $\alpha \in \mathbb{R}$ for query
covariate $x \in \mathcal{X}$ given training sample $D : \mathrm{Fin}\, n \to \mathcal{X} \times
\mathcal{Y}$ and algorithm $A$. -/
def fullConformalSet (A : (Fin (n + 1) → 𝒳 × 𝒴) → 𝒳 → 𝒴)
    (D : Fin n → 𝒳 × 𝒴) (α : ℝ) (x : 𝒳) : Set 𝒴 :=
  {y : 𝒴 | fullConformalScores A D x y (Fin.last n) ≤
    fintypeEmpiricalQuantile (fullConformalScores A D x y) (1 - α)}

/-- Unfolding identity for `fullConformalSet`. -/
lemma fullConformalSet_def (A : (Fin (n + 1) → 𝒳 × 𝒴) → 𝒳 → 𝒴)
    (D : Fin n → 𝒳 × 𝒴) (α : ℝ) (x : 𝒳) :
    fullConformalSet A D α x =
      {y : 𝒴 | fullConformalScores A D x y (Fin.last n) ≤
        fintypeEmpiricalQuantile (fullConformalScores A D x y) (1 - α)} :=
  rfl

/-- Membership characterization for `fullConformalSet`. -/
@[simp, grind =]
lemma mem_fullConformalSet_iff (A : (Fin (n + 1) → 𝒳 × 𝒴) → 𝒳 → 𝒴)
    (D : Fin n → 𝒳 × 𝒴) (α : ℝ) (x : 𝒳) (y : 𝒴) :
    y ∈ fullConformalSet A D α x ↔
      fullConformalScores A D x y (Fin.last n) ≤
        fintypeEmpiricalQuantile (fullConformalScores A D x y) (1 - α) :=
  Iff.rfl

private lemma snoc_castSucc_last {γ : Type*} {m : ℕ} (z : Fin (m + 1) → γ) :
    Fin.snoc (fun i : Fin m ↦ z i.castSucc) (z (Fin.last m)) = z :=
  Fin.snoc_init_self z

/-- **Full conformal prediction coverage theorem** in a second-countable pseudo-metric response
space $(\mathcal{Y}, d)$: if $Z : \mathrm{Fin}(n + 1) \to \Omega \to \mathcal{X} \times
\mathcal{Y}$ is measurable and exchangeable and $A$ is jointly measurable and
permutation-invariant in its $(n + 1)$-point training dataset, then for every $\alpha \in [0, 1]$,
$$1 - \alpha \le \mu(\{Y_n \in \widetilde{C}^\alpha(X_n; Z_0, \dots, Z_{n - 1})\}).$$ -/
theorem fullConformal_coverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [SecondCountableTopology 𝒴]
    {Z : Fin (n + 1) → Ω → 𝒳 × 𝒴} (hZ : ∀ i, Measurable (Z i))
    (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    {A : (Fin (n + 1) → 𝒳 × 𝒴) → 𝒳 → 𝒴} (hA : Measurable (Function.uncurry A))
    (hAsym : ∀ (σ : Equiv.Perm (Fin (n + 1))) (D : Fin (n + 1) → 𝒳 × 𝒴) (x : 𝒳),
      A (D ∘ σ) x = A D x)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | (Z (Fin.last n) ω).2 ∈
      fullConformalSet A (fun i : Fin n ↦ Z i.castSucc ω) α (Z (Fin.last n) ω).1} := by
  let Φ : (Fin (n + 1) → 𝒳 × 𝒴) → (Fin (n + 1) → ℝ) :=
    fun z i ↦ dist (z i).2 (A z (z i).1)
  have hΦ : Measurable Φ := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact (measurable_snd.comp (measurable_pi_apply i)).dist
      (hA.comp (measurable_id.prodMk (measurable_fst.comp (measurable_pi_apply i))))
  have hΦ_equiv : ∀ (σ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → 𝒳 × 𝒴),
      Φ (z ∘ σ) = Φ z ∘ σ := by
    intro σ z
    ext i
    simp [Φ, hAsym σ z]
  let R : Fin (n + 1) → Ω → ℝ := fun i ω ↦ Φ (fun k ↦ Z k ω) i
  have hR_meas : ∀ i, Measurable (R i) := fun i ↦
    (measurable_pi_apply i).comp (hΦ.comp (measurable_pi_iff.mpr hZ))
  have hR_exch : TauCeti.Probability.ExchangeableFamily μ R :=
    exchangeableFamily_of_equivariant hZ hexch hΦ hΦ_equiv
  have hset : {ω | (Z (Fin.last n) ω).2 ∈
      fullConformalSet A (fun i : Fin n ↦ Z i.castSucc ω) α (Z (Fin.last n) ω).1} =
      {ω | R (Fin.last n) ω ≤ fintypeEmpiricalQuantile (fun i ↦ R i ω) (1 - α)} := by
    ext ω
    have hscores :
        fullConformalScores A (fun i : Fin n ↦ Z i.castSucc ω)
          (Z (Fin.last n) ω).1 (Z (Fin.last n) ω).2 = fun i ↦ R i ω := by
      ext i
      rw [fullConformalScores_apply, Prod.mk.eta, snoc_castSucc_last (fun k ↦ Z k ω)]
    simp only [Set.mem_ofPred_eq, mem_fullConformalSet_iff, hscores]
  rw [hset]
  exact measureReal_le_fintypeEmpiricalQuantile_ge hR_meas hR_exch hα (Fin.last n)

/-- Tie-free upper bound for full conformal prediction: under the hypotheses of
`fullConformal_coverage`, if the augmented residuals have zero pairwise tie probability, then for
every $\alpha \in [0, 1)$,
$$\mu(\{Y_n \in \widetilde{C}^\alpha(X_n; Z_0, \dots, Z_{n - 1})\}) \le 1 - \alpha +
(n + 1)^{-1}.$$ -/
theorem fullConformal_coverage_le_of_ae_ne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [SecondCountableTopology 𝒴]
    {Z : Fin (n + 1) → Ω → 𝒳 × 𝒴} (hZ : ∀ i, Measurable (Z i))
    (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    {A : (Fin (n + 1) → 𝒳 × 𝒴) → 𝒳 → 𝒴} (hA : Measurable (Function.uncurry A))
    (hAsym : ∀ (σ : Equiv.Perm (Fin (n + 1))) (D : Fin (n + 1) → 𝒳 × 𝒴) (x : 𝒳),
      A (D ∘ σ) x = A D x)
    (hties : ∀ i j : Fin (n + 1), i ≠ j →
      μ {ω | dist (Z i ω).2 (A (fun k ↦ Z k ω) (Z i ω).1) =
        dist (Z j ω).2 (A (fun k ↦ Z k ω) (Z j ω).1)} = 0)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    μ.real {ω | (Z (Fin.last n) ω).2 ∈
        fullConformalSet A (fun i : Fin n ↦ Z i.castSucc ω) α (Z (Fin.last n) ω).1} ≤
      1 - α + ((n : ℝ) + 1)⁻¹ := by
  let Φ : (Fin (n + 1) → 𝒳 × 𝒴) → (Fin (n + 1) → ℝ) :=
    fun z i ↦ dist (z i).2 (A z (z i).1)
  have hΦ : Measurable Φ := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact (measurable_snd.comp (measurable_pi_apply i)).dist
      (hA.comp (measurable_id.prodMk (measurable_fst.comp (measurable_pi_apply i))))
  have hΦ_equiv : ∀ (σ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → 𝒳 × 𝒴),
      Φ (z ∘ σ) = Φ z ∘ σ := by
    intro σ z
    ext i
    simp [Φ, hAsym σ z]
  let R : Fin (n + 1) → Ω → ℝ := fun i ω ↦ Φ (fun k ↦ Z k ω) i
  have hR_meas : ∀ i, Measurable (R i) := fun i ↦
    (measurable_pi_apply i).comp (hΦ.comp (measurable_pi_iff.mpr hZ))
  have hR_exch : TauCeti.Probability.ExchangeableFamily μ R :=
    exchangeableFamily_of_equivariant hZ hexch hΦ hΦ_equiv
  have hset : {ω | (Z (Fin.last n) ω).2 ∈
      fullConformalSet A (fun i : Fin n ↦ Z i.castSucc ω) α (Z (Fin.last n) ω).1} =
      {ω | R (Fin.last n) ω ≤ fintypeEmpiricalQuantile (fun i ↦ R i ω) (1 - α)} := by
    ext ω
    have hscores :
        fullConformalScores A (fun i : Fin n ↦ Z i.castSucc ω)
          (Z (Fin.last n) ω).1 (Z (Fin.last n) ω).2 = fun i ↦ R i ω := by
      ext i
      rw [fullConformalScores_apply, Prod.mk.eta, snoc_castSucc_last (fun k ↦ Z k ω)]
    simp only [Set.mem_ofPred_eq, mem_fullConformalSet_iff, hscores]
  rw [hset]
  have hle :=
    measureReal_le_fintypeEmpiricalQuantile_le_of_ae_ne hR_meas hR_exch hties hα (Fin.last n)
  simpa [Fintype.card_fin] using hle

/-- Scalar i.i.d. specialization of full conformal prediction: for i.i.d. measurable pairs
$(X_0, Y_0), \dots, (X_n, Y_n)$ in $\mathcal{X} \times \mathbb{R}$, any symmetric jointly
measurable regression algorithm $A$, and any $\alpha \in [0, 1]$,
$$1 - \alpha \le
\mu(\{Y_n \in \widetilde{C}^\alpha(X_n; (X_0, Y_0), \dots, (X_{n - 1}, Y_{n - 1}))\}).$$ -/
theorem fullConformal_coverage_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace 𝒳]
    {X : Fin (n + 1) → Ω → 𝒳} {Y : Fin (n + 1) → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    {A : (Fin (n + 1) → 𝒳 × ℝ) → 𝒳 → ℝ} (hA : Measurable (Function.uncurry A))
    (hAsym : ∀ (σ : Equiv.Perm (Fin (n + 1))) (D : Fin (n + 1) → 𝒳 × ℝ) (x : 𝒳),
      A (D ∘ σ) x = A D x)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | Y (Fin.last n) ω ∈
      fullConformalSet A (fun i : Fin n ↦ (X i.castSucc ω, Y i.castSucc ω)) α
        (X (Fin.last n) ω)} := by
  have hexch : TauCeti.Probability.ExchangeableFamily μ (fun i ω ↦ (X i ω, Y i ω)) :=
    (TauCeti.Probability.MixedIIDWith.of_iIndepFun_identDistrib_at 0 hindep
      hident).exchangeableFamily
  exact fullConformal_coverage (fun i ↦ (hX i).prodMk (hY i)) hexch hA hAsym hα

end FullConformal

/-! ### 2. Split Conformal Prediction -/

section SplitConformal

/-- The conformalized split quantile of $n$ calibration scores
$s : \mathrm{Fin}\, n \to \mathbb{R}$ at level $u \in \mathbb{R}$, valued in `WithTop ℝ`. When
$n \ge 1$ and $(n + 1) u \le n$, it equals the finite empirical quantile at the inflated level
$\frac{n + 1}{n} u$; when $(n + 1) u > n$, it equals $\top$ (corresponding to the full response
space); and for $u \le 0$ it defaults to $0$. -/
def splitConformalQuantile {n : ℕ} (s : Fin n → ℝ) (u : ℝ) : WithTop ℝ :=
  if h : 0 < n ∧ ((n : ℝ) + 1) * u ≤ (n : ℝ) then
    have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
    ↑(fintypeEmpiricalQuantile s (((n : ℝ) + 1) / (n : ℝ) * u))
  else if u ≤ 0 then
    ↑(0 : ℝ)
  else
    ⊤

/-- Unfolding identity for `splitConformalQuantile`. -/
lemma splitConformalQuantile_def {n : ℕ} (s : Fin n → ℝ) (u : ℝ) :
    splitConformalQuantile s u =
      if h : 0 < n ∧ ((n : ℝ) + 1) * u ≤ (n : ℝ) then
        have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
        ↑(fintypeEmpiricalQuantile s (((n : ℝ) + 1) / (n : ℝ) * u))
      else if u ≤ 0 then
        ↑(0 : ℝ)
      else
        ⊤ :=
  rfl

/-- Finite real value of `splitConformalQuantile` when $n \ge 1$ and $(n + 1) u \le n$. -/
lemma splitConformalQuantile_eq_coe {n : ℕ} [NeZero n] (s : Fin n → ℝ) {u : ℝ}
    (hu : ((n : ℝ) + 1) * u ≤ (n : ℝ)) :
    splitConformalQuantile s u = ↑(fintypeEmpiricalQuantile s (((n : ℝ) + 1) / (n : ℝ) * u)) := by
  have hpos : 0 < n := NeZero.pos n
  simp [splitConformalQuantile_def, hpos, hu]

/-- Overflow value `⊤` of `splitConformalQuantile` whenever $n < (n + 1) u$. -/
lemma splitConformalQuantile_eq_top {n : ℕ} (s : Fin n → ℝ) {u : ℝ}
    (hu : (n : ℝ) < ((n : ℝ) + 1) * u) :
    splitConformalQuantile s u = ⊤ := by
  have hu_pos : 0 < u := by
    have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  simp [splitConformalQuantile_def, hu.not_ge, hu_pos.not_ge]

/-- Default value `↑(0 : ℝ)` of `splitConformalQuantile` at any nonpositive level $u \le 0$. -/
@[simp]
lemma splitConformalQuantile_of_nonpos {n : ℕ} (s : Fin n → ℝ) {u : ℝ} (hu : u ≤ 0) :
    splitConformalQuantile s u = ↑(0 : ℝ) := by
  rw [splitConformalQuantile_def]
  split_ifs with h
  · dsimp only
    have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
    have hu' : ((n : ℝ) + 1) / (n : ℝ) * u ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hu
    rw [fintypeEmpiricalQuantile_of_nonpos s hu']
  · rfl

/-- Permutation invariance of `splitConformalQuantile`. -/
@[simp]
theorem splitConformalQuantile_comp_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ)
    (u : ℝ) :
    splitConformalQuantile (s ∘ σ) u = splitConformalQuantile s u := by
  rw [splitConformalQuantile_def, splitConformalQuantile_def]
  split_ifs with h
  · dsimp only
    have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
    rw [fintypeEmpiricalQuantile_comp_equiv]
  · rfl
  · rfl

/-- **Key finite-sample split conformal equivalence**: for every $n \in \mathbb{N}$, every
calibration score vector $s : \mathrm{Fin}\, n \to \mathbb{R}$, every candidate test score
$r \in \mathbb{R}$, and every level $u \in (0, 1]$,
$$r \le \hat{q}_u(s_0, \dots, s_{n - 1}, r) \iff r \le \hat{q}^{\mathrm{split}}_u(s).$$ -/
theorem le_fintypeEmpiricalQuantile_snoc_iff_le_splitConformalQuantile {n : ℕ} (s : Fin n → ℝ)
    (r : ℝ) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    r ≤ fintypeEmpiricalQuantile (Fin.snoc s r) u ↔
      (r : WithTop ℝ) ≤ splitConformalQuantile s u := by
  rw [le_fintypeEmpiricalQuantile_iff (Fin.snoc s r) hu.1 hu.2,
    empiricalMeasureOfFintype_measureReal_apply (Fin.snoc s r) measurableSet_Iio,
    Fintype.card_fin, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Set.mem_Iio, lt_self_iff_false, not_false_eq_true,
    Set.indicator_of_notMem, add_zero, Nat.cast_add, Nat.cast_one]
  set c : ℝ := ∑ i : Fin n, (Set.Iio r).indicator (1 : ℝ → ℝ) (s i)
  have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul_iff : ((n : ℝ) + 1)⁻¹ * c < u ↔ c < ((n : ℝ) + 1) * u := by
    rw [← div_eq_inv_mul, div_lt_iff₀ hnp, mul_comm u]
  rw [hmul_iff]
  rcases le_or_gt (((n : ℝ) + 1) * u) (n : ℝ) with hle | hgt
  · have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      simp only [Nat.cast_zero, zero_add, one_mul] at hle
      exact hu.1.not_ge hle
    have : NeZero n := ⟨hn_pos.ne'⟩
    have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [splitConformalQuantile_eq_coe s hle, WithTop.coe_le_coe]
    have hu'0 : 0 < ((n : ℝ) + 1) / (n : ℝ) * u := mul_pos (div_pos hnp hn_pos_real) hu.1
    have hu'1 : ((n : ℝ) + 1) / (n : ℝ) * u ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hn_pos_real]
      exact hle
    rw [le_fintypeEmpiricalQuantile_iff s hu'0 hu'1,
      empiricalMeasureOfFintype_measureReal_apply s measurableSet_Iio, Fintype.card_fin]
    change c < ((n : ℝ) + 1) * u ↔ (n : ℝ)⁻¹ * c < ((n : ℝ) + 1) / (n : ℝ) * u
    rw [← div_eq_inv_mul, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hn_pos_real]
  · rw [splitConformalQuantile_eq_top s hgt]
    simp only [le_top, iff_true]
    have hc_le : c ≤ (n : ℝ) := by
      have hle_sum : c ≤ ∑ _ : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : s i < r <;> simp [hi]
      simpa using hle_sum
    exact hc_le.trans_lt hgt

private lemma splitConformal_event_eq {Ω : Type*} {n₂ : ℕ} (R : Fin (n₂ + 1) → Ω → ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    {ω | (R (Fin.last n₂) ω : WithTop ℝ) ≤
      splitConformalQuantile (fun i : Fin n₂ ↦ R i.castSucc ω) u} =
      {ω | R (Fin.last n₂) ω ≤ fintypeEmpiricalQuantile (fun i ↦ R i ω) u} := by
  ext ω
  have h := le_fintypeEmpiricalQuantile_snoc_iff_le_splitConformalQuantile
    (fun i : Fin n₂ ↦ R i.castSucc ω) (R (Fin.last n₂) ω) hu
  rw [snoc_castSucc_last (fun i ↦ R i ω)] at h
  exact h.symm

/-- **Abstract split conformal coverage lower bound**: for any measurable exchangeable real scores
$(R_0, \dots, R_{n_2})$ and any $\alpha \in [0, 1]$,
$$1 - \alpha \le
\mu(\{R_{n_2} \le \hat{q}^{\mathrm{split}}_{1 - \alpha}(R_0, \dots, R_{n_2 - 1})\}).$$ -/
theorem splitConformal_coverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n₂ : ℕ} {R : Fin (n₂ + 1) → Ω → ℝ}
    (hR : ∀ i, Measurable (R i)) (hexch : TauCeti.Probability.ExchangeableFamily μ R)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | (R (Fin.last n₂) ω : WithTop ℝ) ≤
      splitConformalQuantile (fun i : Fin n₂ ↦ R i.castSucc ω) (1 - α)} := by
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · simp [measureReal_nonneg]
  · have hu : 1 - α ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith [hα.1]⟩
    rw [splitConformal_event_eq R hu]
    exact measureReal_le_fintypeEmpiricalQuantile_ge hR hexch hα (Fin.last n₂)

/-- Exact tie-free coverage formula for split conformal prediction: if $(R_0, \dots, R_{n_2})$ is
measurable, exchangeable, and has zero pairwise tie probability, then for every $\alpha \in [0, 1)$,
$$\mu(\{R_{n_2} \le \hat{q}^{\mathrm{split}}_{1 - \alpha}(R_0, \dots, R_{n_2 - 1})\}) =
\frac{\lceil (n_2 + 1)(1 - \alpha) \rceil}{n_2 + 1}.$$ -/
theorem splitConformal_coverage_eq_of_ae_ne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n₂ : ℕ} {R : Fin (n₂ + 1) → Ω → ℝ}
    (hR : ∀ i, Measurable (R i)) (hexch : TauCeti.Probability.ExchangeableFamily μ R)
    (hties : ∀ i j : Fin (n₂ + 1), i ≠ j → μ {ω | R i ω = R j ω} = 0)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    μ.real {ω | (R (Fin.last n₂) ω : WithTop ℝ) ≤
        splitConformalQuantile (fun i : Fin n₂ ↦ R i.castSucc ω) (1 - α)} =
      (⌈((n₂ : ℝ) + 1) * (1 - α)⌉₊ : ℝ) / ((n₂ : ℝ) + 1) := by
  have hu : 1 - α ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rw [splitConformal_event_eq R hu]
  have heq := measureReal_le_fintypeEmpiricalQuantile_eq_of_ae_ne hR hexch hties hα (Fin.last n₂)
  simpa [Fintype.card_fin] using heq

/-- Tie-free coverage upper bound for split conformal prediction: under exchangeability and zero
pairwise tie probability, for every $\alpha \in [0, 1)$,
$$\mu(\{R_{n_2} \le \hat{q}^{\mathrm{split}}_{1 - \alpha}(R_0, \dots, R_{n_2 - 1})\}) \le
1 - \alpha + (n_2 + 1)^{-1}.$$ -/
theorem splitConformal_coverage_le_of_ae_ne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n₂ : ℕ} {R : Fin (n₂ + 1) → Ω → ℝ}
    (hR : ∀ i, Measurable (R i)) (hexch : TauCeti.Probability.ExchangeableFamily μ R)
    (hties : ∀ i j : Fin (n₂ + 1), i ≠ j → μ {ω | R i ω = R j ω} = 0)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    μ.real {ω | (R (Fin.last n₂) ω : WithTop ℝ) ≤
        splitConformalQuantile (fun i : Fin n₂ ↦ R i.castSucc ω) (1 - α)} ≤
      1 - α + ((n₂ : ℝ) + 1)⁻¹ := by
  have hu : 1 - α ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rw [splitConformal_event_eq R hu]
  have hle := measureReal_le_fintypeEmpiricalQuantile_le_of_ae_ne hR hexch hties hα (Fin.last n₂)
  simpa [Fintype.card_fin] using hle

variable {𝒳 𝒴 : Type*} [PseudoMetricSpace 𝒴]

/-- Split conformal prediction set in a pseudo-metric response space $(\mathcal{Y}, d)$ built from
a fitted regression predictor $\widehat{m} : \mathcal{X} \to \mathcal{Y}$ and a calibration sample
$D : \mathrm{Fin}\, n_2 \to \mathcal{X} \times \mathcal{Y}$. -/
def metricSplitConformalSet {n₂ : ℕ} (mHat : 𝒳 → 𝒴) (D : Fin n₂ → 𝒳 × 𝒴) (α : ℝ) (x : 𝒳) : Set 𝒴 :=
  {y : 𝒴 | (dist y (mHat x) : WithTop ℝ) ≤
    splitConformalQuantile (fun i ↦ dist (D i).2 (mHat (D i).1)) (1 - α)}

/-- Unfolding identity for `metricSplitConformalSet`. -/
lemma metricSplitConformalSet_def {n₂ : ℕ} (mHat : 𝒳 → 𝒴) (D : Fin n₂ → 𝒳 × 𝒴) (α : ℝ) (x : 𝒳) :
    metricSplitConformalSet mHat D α x =
      {y : 𝒴 | (dist y (mHat x) : WithTop ℝ) ≤
        splitConformalQuantile (fun i ↦ dist (D i).2 (mHat (D i).1)) (1 - α)} :=
  rfl

/-- Membership characterization for `metricSplitConformalSet`. -/
@[simp, grind =]
lemma mem_metricSplitConformalSet_iff {n₂ : ℕ} (mHat : 𝒳 → 𝒴) (D : Fin n₂ → 𝒳 × 𝒴) (α : ℝ)
    (x : 𝒳) (y : 𝒴) :
    y ∈ metricSplitConformalSet mHat D α x ↔
      (dist y (mHat x) : WithTop ℝ) ≤
        splitConformalQuantile (fun i ↦ dist (D i).2 (mHat (D i).1)) (1 - α) :=
  Iff.rfl

/-- Whenever $n_2 \ge 1$ and $(n_2 + 1)(1 - \alpha) \le n_2$, `metricSplitConformalSet` is the
closed metric ball centered at $\widehat{m}(x)$ whose radius is the inflated empirical quantile of
the calibration distances. -/
theorem metricSplitConformalSet_eq_closedBall {n₂ : ℕ} [NeZero n₂] (mHat : 𝒳 → 𝒴)
    (D : Fin n₂ → 𝒳 × 𝒴) {α : ℝ} (hα : ((n₂ : ℝ) + 1) * (1 - α) ≤ (n₂ : ℝ)) (x : 𝒳) :
    metricSplitConformalSet mHat D α x =
      Metric.closedBall (mHat x)
        (fintypeEmpiricalQuantile (fun i ↦ dist (D i).2 (mHat (D i).1))
          (((n₂ : ℝ) + 1) / (n₂ : ℝ) * (1 - α))) := by
  ext y
  rw [mem_metricSplitConformalSet_iff, splitConformalQuantile_eq_coe _ hα, WithTop.coe_le_coe,
    Metric.mem_closedBall]

/-- Whenever $n_2 < (n_2 + 1)(1 - \alpha)$, `metricSplitConformalSet` equals the entire response
space `Set.univ`. -/
theorem metricSplitConformalSet_eq_univ {n₂ : ℕ} (mHat : 𝒳 → 𝒴) (D : Fin n₂ → 𝒳 × 𝒴) {α : ℝ}
    (hα : (n₂ : ℝ) < ((n₂ : ℝ) + 1) * (1 - α)) (x : 𝒳) :
    metricSplitConformalSet mHat D α x = Set.univ := by
  ext y
  rw [mem_metricSplitConformalSet_iff, splitConformalQuantile_eq_top _ hα]
  simp

private lemma measurableSet_le_splitConformalQuantile {Ω : Type*} [MeasurableSpace Ω] {n₂ : ℕ}
    {R : Fin (n₂ + 1) → Ω → ℝ} (hR : ∀ i, Measurable (R i)) (u : ℝ) :
    MeasurableSet {ω | (R (Fin.last n₂) ω : WithTop ℝ) ≤
      splitConformalQuantile (fun i : Fin n₂ ↦ R i.castSucc ω) u} := by
  by_cases h : 0 < n₂ ∧ ((n₂ : ℝ) + 1) * u ≤ (n₂ : ℝ)
  · have : NeZero n₂ := ⟨h.1.ne'⟩
    have hset : {ω | (R (Fin.last n₂) ω : WithTop ℝ) ≤
        splitConformalQuantile (fun i : Fin n₂ ↦ R i.castSucc ω) u} =
        {ω | R (Fin.last n₂) ω ≤ fintypeEmpiricalQuantile (fun i : Fin n₂ ↦ R i.castSucc ω)
          (((n₂ : ℝ) + 1) / (n₂ : ℝ) * u)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [splitConformalQuantile_eq_coe _ h.2, WithTop.coe_le_coe]
    rw [hset]
    exact measurableSet_le (hR (Fin.last n₂))
      ((measurable_fintypeEmpiricalQuantile _).comp (measurable_pi_iff.mpr fun i ↦ hR i.castSucc))
  · by_cases hu0 : u ≤ 0
    · have hset : {ω | (R (Fin.last n₂) ω : WithTop ℝ) ≤
          splitConformalQuantile (fun i : Fin n₂ ↦ R i.castSucc ω) u} =
          {ω | R (Fin.last n₂) ω ≤ 0} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        rw [splitConformalQuantile_of_nonpos _ hu0, WithTop.coe_le_coe]
      rw [hset]
      exact measurableSet_le (hR (Fin.last n₂)) measurable_const
    · have hgt : (n₂ : ℝ) < ((n₂ : ℝ) + 1) * u := by
        push Not at h hu0
        rcases Nat.eq_zero_or_pos n₂ with rfl | hn
        · simpa using hu0
        · exact h hn
      have hset : {ω | (R (Fin.last n₂) ω : WithTop ℝ) ≤
          splitConformalQuantile (fun i : Fin n₂ ↦ R i.castSucc ω) u} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        rw [splitConformalQuantile_eq_top _ hgt]
        simp
      rw [hset]
      exact MeasurableSet.univ

/-- **Fixed-predictor split conformal coverage theorem**: for a fixed measurable predictor
$\widehat{m} : \mathcal{X} \to \mathcal{Y}$, measurable exchangeable calibration and test data
$Z : \mathrm{Fin}(n_2 + 1) \to \Omega \to \mathcal{X} \times \mathcal{Y}$, and any
$\alpha \in [0, 1]$,
$$1 - \alpha \le
\mu(\{Y_{n_2} \in \widehat{C}^\alpha(X_{n_2}; \widehat{m}, Z_0, \dots, Z_{n_2 - 1})\}).$$ -/
theorem metricSplitConformalSet_coverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [SecondCountableTopology 𝒴] {n₂ : ℕ}
    {mHat : 𝒳 → 𝒴} (hmHat : Measurable mHat)
    {Z : Fin (n₂ + 1) → Ω → 𝒳 × 𝒴} (hZ : ∀ i, Measurable (Z i))
    (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | (Z (Fin.last n₂) ω).2 ∈
      metricSplitConformalSet mHat (fun i : Fin n₂ ↦ Z i.castSucc ω) α (Z (Fin.last n₂) ω).1} := by
  have hf : Measurable (fun p : 𝒳 × 𝒴 ↦ dist p.2 (mHat p.1)) :=
    measurable_snd.dist (hmHat.comp measurable_fst)
  have hR_meas : ∀ i, Measurable (fun ω ↦ dist (Z i ω).2 (mHat (Z i ω).1)) :=
    fun i ↦ hf.comp (hZ i)
  have hR_exch : TauCeti.Probability.ExchangeableFamily μ
      (fun i ω ↦ dist (Z i ω).2 (mHat (Z i ω).1)) :=
    exchangeableFamily_of_comp hZ hexch hf
  exact splitConformal_coverage hR_meas hR_exch hα

/-- Tie-free coverage upper bound for `metricSplitConformalSet` with a fixed measurable predictor
$\widehat{m} : \mathcal{X} \to \mathcal{Y}$. -/
theorem metricSplitConformalSet_coverage_le_of_ae_ne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [SecondCountableTopology 𝒴] {n₂ : ℕ}
    {mHat : 𝒳 → 𝒴} (hmHat : Measurable mHat)
    {Z : Fin (n₂ + 1) → Ω → 𝒳 × 𝒴} (hZ : ∀ i, Measurable (Z i))
    (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    (hties : ∀ i j : Fin (n₂ + 1), i ≠ j →
      μ {ω | dist (Z i ω).2 (mHat (Z i ω).1) = dist (Z j ω).2 (mHat (Z j ω).1)} = 0)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    μ.real {ω | (Z (Fin.last n₂) ω).2 ∈
        metricSplitConformalSet mHat (fun i : Fin n₂ ↦ Z i.castSucc ω) α (Z (Fin.last n₂) ω).1} ≤
      1 - α + ((n₂ : ℝ) + 1)⁻¹ := by
  have hf : Measurable (fun p : 𝒳 × 𝒴 ↦ dist p.2 (mHat p.1)) :=
    measurable_snd.dist (hmHat.comp measurable_fst)
  have hR_meas : ∀ i, Measurable (fun ω ↦ dist (Z i ω).2 (mHat (Z i ω).1)) :=
    fun i ↦ hf.comp (hZ i)
  have hR_exch : TauCeti.Probability.ExchangeableFamily μ
      (fun i ω ↦ dist (Z i ω).2 (mHat (Z i ω).1)) :=
    exchangeableFamily_of_comp hZ hexch hf
  exact splitConformal_coverage_le_of_ae_ne hR_meas hR_exch hties hα

/-- **Unconditional split conformal ball coverage theorem (product-measure form)**: if a
training-fitted predictor $\widehat{m} : \Omega_1 \to \mathcal{X} \to \mathcal{Y}$ is jointly
measurable on $(\Omega_1, \mu_1)$ and the calibration and test sample
$Z : \mathrm{Fin}(n_2 + 1) \to \Omega_2 \to \mathcal{X} \times \mathcal{Y}$ is measurable and
exchangeable on $(\Omega_2, \mu_2)$, then under the product probability measure
$\mu_1 \otimes \mu_2$, for every $\alpha \in [0, 1]$,
$$1 - \alpha \le (\mu_1 \otimes \mu_2)(\{Y_{n_2} \in
\widehat{C}^\alpha(X_{n_2}; \widehat{m}(\omega_1), Z_0, \dots, Z_{n_2 - 1})\}).$$ -/
theorem splitConformalBall_coverage {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [SecondCountableTopology 𝒴] {n₂ : ℕ}
    {mHat : Ω₁ → 𝒳 → 𝒴} (hmHat : Measurable (Function.uncurry mHat))
    {Z : Fin (n₂ + 1) → Ω₂ → 𝒳 × 𝒴} (hZ : ∀ i, Measurable (Z i))
    (hexch : TauCeti.Probability.ExchangeableFamily μ₂ Z)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ (μ₁.prod μ₂).real
      {ω : Ω₁ × Ω₂ | (Z (Fin.last n₂) ω.2).2 ∈
        metricSplitConformalSet (mHat ω.1) (fun i : Fin n₂ ↦ Z i.castSucc ω.2) α
          (Z (Fin.last n₂) ω.2).1} := by
  let R : Fin (n₂ + 1) → Ω₁ × Ω₂ → ℝ :=
    fun i ω ↦ dist (Z i ω.2).2 (mHat ω.1 (Z i ω.2).1)
  have hR_meas : ∀ i, Measurable (R i) := fun i ↦
    (measurable_snd.comp ((hZ i).comp measurable_snd)).dist
      (hmHat.comp (measurable_fst.prodMk (measurable_fst.comp ((hZ i).comp measurable_snd))))
  set E : Set (Ω₁ × Ω₂) :=
    {ω : Ω₁ × Ω₂ | (Z (Fin.last n₂) ω.2).2 ∈
      metricSplitConformalSet (mHat ω.1) (fun i : Fin n₂ ↦ Z i.castSucc ω.2) α
        (Z (Fin.last n₂) ω.2).1}
  have hE_meas : MeasurableSet E := measurableSet_le_splitConformalQuantile hR_meas (1 - α)
  have hslice : ∀ ω₁ : Ω₁, ENNReal.ofReal (1 - α) ≤ μ₂ (Prod.mk ω₁ ⁻¹' E) := by
    intro ω₁
    have hm_slice : Measurable (mHat ω₁) :=
      hmHat.comp (measurable_const.prodMk measurable_id)
    have hcov := metricSplitConformalSet_coverage hm_slice hZ hexch hα
    rw [Measure.real, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ₂ _)] at hcov
    exact hcov
  have hprod_ge : ENNReal.ofReal (1 - α) ≤ (μ₁.prod μ₂) E := by
    rw [Measure.prod_apply hE_meas]
    calc ENNReal.ofReal (1 - α)
        = ∫⁻ _ : Ω₁, ENNReal.ofReal (1 - α) ∂μ₁ := by simp
      _ ≤ ∫⁻ ω₁, μ₂ (Prod.mk ω₁ ⁻¹' E) ∂μ₁ := lintegral_mono hslice
  rw [Measure.real, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (μ₁.prod μ₂) _)]
  exact hprod_ge

/-- Unconditional tie-free upper bound for split conformal balls under the product probability
measure $\mu_1 \otimes \mu_2$: if for $\mu_1$-almost every training realization $\omega_1$ the
calibration and test residuals have zero pairwise tie probability under $\mu_2$, then for every
$\alpha \in [0, 1)$,
$$(\mu_1 \otimes \mu_2)(\{Y_{n_2} \in
\widehat{C}^\alpha(X_{n_2}; \widehat{m}(\omega_1), Z_0, \dots, Z_{n_2 - 1})\}) \le
1 - \alpha + (n_2 + 1)^{-1}.$$ -/
theorem splitConformalBall_coverage_le_of_ae_ne {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [SecondCountableTopology 𝒴] {n₂ : ℕ}
    {mHat : Ω₁ → 𝒳 → 𝒴} (hmHat : Measurable (Function.uncurry mHat))
    {Z : Fin (n₂ + 1) → Ω₂ → 𝒳 × 𝒴} (hZ : ∀ i, Measurable (Z i))
    (hexch : TauCeti.Probability.ExchangeableFamily μ₂ Z)
    (hties : ∀ᵐ ω₁ ∂μ₁, ∀ i j : Fin (n₂ + 1), i ≠ j →
      μ₂ {ω₂ | dist (Z i ω₂).2 (mHat ω₁ (Z i ω₂).1) =
        dist (Z j ω₂).2 (mHat ω₁ (Z j ω₂).1)} = 0)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    (μ₁.prod μ₂).real
        {ω : Ω₁ × Ω₂ | (Z (Fin.last n₂) ω.2).2 ∈
          metricSplitConformalSet (mHat ω.1) (fun i : Fin n₂ ↦ Z i.castSucc ω.2) α
            (Z (Fin.last n₂) ω.2).1} ≤
      1 - α + ((n₂ : ℝ) + 1)⁻¹ := by
  let R : Fin (n₂ + 1) → Ω₁ × Ω₂ → ℝ :=
    fun i ω ↦ dist (Z i ω.2).2 (mHat ω.1 (Z i ω.2).1)
  have hR_meas : ∀ i, Measurable (R i) := fun i ↦
    (measurable_snd.comp ((hZ i).comp measurable_snd)).dist
      (hmHat.comp (measurable_fst.prodMk (measurable_fst.comp ((hZ i).comp measurable_snd))))
  set E : Set (Ω₁ × Ω₂) :=
    {ω : Ω₁ × Ω₂ | (Z (Fin.last n₂) ω.2).2 ∈
      metricSplitConformalSet (mHat ω.1) (fun i : Fin n₂ ↦ Z i.castSucc ω.2) α
        (Z (Fin.last n₂) ω.2).1}
  have hE_meas : MeasurableSet E := measurableSet_le_splitConformalQuantile hR_meas (1 - α)
  have hbound_nonneg : 0 ≤ 1 - α + ((n₂ : ℝ) + 1)⁻¹ := by
    have : (0 : ℝ) ≤ ((n₂ : ℝ) + 1)⁻¹ := by positivity
    linarith [hα.2]
  have hslice :
      ∀ᵐ ω₁ ∂μ₁, μ₂ (Prod.mk ω₁ ⁻¹' E) ≤ ENNReal.ofReal (1 - α + ((n₂ : ℝ) + 1)⁻¹) := by
    filter_upwards [hties] with ω₁ hω₁
    have hm_slice : Measurable (mHat ω₁) :=
      hmHat.comp (measurable_const.prodMk measurable_id)
    have hcov := metricSplitConformalSet_coverage_le_of_ae_ne hm_slice hZ hexch hω₁ hα
    rw [Measure.real,
      ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ₂ _) hbound_nonneg] at hcov
    exact hcov
  have hprod_le : (μ₁.prod μ₂) E ≤ ENNReal.ofReal (1 - α + ((n₂ : ℝ) + 1)⁻¹) := by
    rw [Measure.prod_apply hE_meas]
    calc ∫⁻ ω₁, μ₂ (Prod.mk ω₁ ⁻¹' E) ∂μ₁
        ≤ ∫⁻ _ : Ω₁, ENNReal.ofReal (1 - α + ((n₂ : ℝ) + 1)⁻¹) ∂μ₁ :=
          lintegral_mono_ae hslice
      _ = ENNReal.ofReal (1 - α + ((n₂ : ℝ) + 1)⁻¹) := by simp
  rw [Measure.real,
    ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top (μ₁.prod μ₂) _) hbound_nonneg]
  exact hprod_le

private lemma isProbabilityMeasure_of_map {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → γ} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma exchangeableFamily_id_map {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} {Z : Fin m → Ω → γ}
    (hZ : ∀ i, Measurable (Z i)) (hexch : TauCeti.Probability.ExchangeableFamily μ Z) :
    TauCeti.Probability.ExchangeableFamily (μ.map (fun ω i ↦ Z i ω))
      (fun i (z : Fin m → γ) ↦ z i) := by
  have hZ_joint : Measurable (fun ω i ↦ Z i ω) := measurable_pi_iff.mpr hZ
  have : IsProbabilityMeasure (μ.map (fun ω i ↦ Z i ω)) := isProbabilityMeasure_of_map hZ_joint
  rw [exchangeableFamily_iff_forall_perm_map_eq fun i ↦ (measurable_pi_apply i).aemeasurable]
  intro σ
  have hperm_meas : Measurable (fun (z : Fin m → γ) i ↦ z (σ i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)
  rw [Measure.map_map hperm_meas hZ_joint, Measure.map_id']
  exact (exchangeableFamily_iff_forall_perm_map_eq fun i ↦ (hZ i).aemeasurable).mp hexch σ

/-- **Unconditional split conformal ball coverage theorem (single-space independent-split form)**:
on a single probability space $(\Omega, \mu)$, if the training data $D_{\mathrm{train}} : \Omega
\to \Theta$ is independent of the exchangeable calibration and test sample
$Z : \mathrm{Fin}(n_2 + 1) \to \Omega \to \mathcal{X} \times \mathcal{Y}$ and
$\widehat{m} : \Theta \to \mathcal{X} \to \mathcal{Y}$ is jointly measurable, then for every
$\alpha \in [0, 1]$,
$$1 - \alpha \le \mu(\{Y_{n_2} \in
\widehat{C}^\alpha(X_{n_2}; \widehat{m}(D_{\mathrm{train}}), Z_0, \dots, Z_{n_2 - 1})\}).$$ -/
theorem splitConformalBall_coverage_of_indepFun {Ω Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [SecondCountableTopology 𝒴] {n₂ : ℕ}
    {D_train : Ω → Θ} (hD : Measurable D_train)
    {mHat : Θ → 𝒳 → 𝒴} (hmHat : Measurable (Function.uncurry mHat))
    {Z : Fin (n₂ + 1) → Ω → 𝒳 × 𝒴} (hZ : ∀ i, Measurable (Z i))
    (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    (hindep : IndepFun D_train (fun ω i ↦ Z i ω) μ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | (Z (Fin.last n₂) ω).2 ∈
      metricSplitConformalSet (mHat (D_train ω)) (fun i : Fin n₂ ↦ Z i.castSucc ω) α
        (Z (Fin.last n₂) ω).1} := by
  have hZ_joint : Measurable (fun ω i ↦ Z i ω) := measurable_pi_iff.mpr hZ
  have hμ₁ : IsProbabilityMeasure (μ.map D_train) := isProbabilityMeasure_of_map hD
  have hμ₂ : IsProbabilityMeasure (μ.map (fun ω i ↦ Z i ω)) :=
    isProbabilityMeasure_of_map hZ_joint
  have hexch_map := exchangeableFamily_id_map hZ hexch
  let R : Fin (n₂ + 1) → Θ × (Fin (n₂ + 1) → 𝒳 × 𝒴) → ℝ :=
    fun i p ↦ dist (p.2 i).2 (mHat p.1 (p.2 i).1)
  have hR_meas : ∀ i, Measurable (R i) := fun i ↦
    (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)).dist
      (hmHat.comp (measurable_fst.prodMk
        (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))))
  set E : Set (Θ × (Fin (n₂ + 1) → 𝒳 × 𝒴)) :=
    {p | (p.2 (Fin.last n₂)).2 ∈
      metricSplitConformalSet (mHat p.1) (fun i : Fin n₂ ↦ p.2 i.castSucc) α (p.2 (Fin.last n₂)).1}
  have hE_meas : MeasurableSet E := measurableSet_le_splitConformalQuantile hR_meas (1 - α)
  have hmap_prod : μ.map (fun ω ↦ (D_train ω, fun i ↦ Z i ω)) =
      (μ.map D_train).prod (μ.map (fun ω i ↦ Z i ω)) :=
    hindep.map_prod_eq_prod_map_map hD.aemeasurable hZ_joint.aemeasurable
  have hpre : (fun ω ↦ (D_train ω, fun i ↦ Z i ω)) ⁻¹' E =
      {ω | (Z (Fin.last n₂) ω).2 ∈
        metricSplitConformalSet (mHat (D_train ω)) (fun i : Fin n₂ ↦ Z i.castSucc ω) α
          (Z (Fin.last n₂) ω).1} := rfl
  rw [← hpre, ← map_measureReal_apply (hD.prodMk hZ_joint) hE_meas, hmap_prod]
  exact splitConformalBall_coverage hmHat (fun i ↦ measurable_pi_apply i) hexch_map hα

end SplitConformal

/-! ### 3. Conformalized Signed-Residual Radius Calibration -/

section ConformalizedRadius

variable {𝒳 𝒴 : Type*} [PseudoMetricSpace 𝒴]

/-- Conformalized heteroscedastic ball prediction set in a pseudo-metric response space
$(\mathcal{Y}, d)$ built from a preliminary predictor $\widehat{m} : \mathcal{X} \to \mathcal{Y}$,
a preliminary local radius function $\widehat{r} : \mathcal{X} \to \mathbb{R}$, and a calibration
sample $D : \mathrm{Fin}\, n \to \mathcal{X} \times \mathcal{Y}$ via the signed nonconformity
scores $S_i = d(Y_i, \widehat{m}(X_i)) - \widehat{r}(X_i)$. -/
def conformalizedRadiusSet {n : ℕ} (mHat : 𝒳 → 𝒴) (rHat : 𝒳 → ℝ)
    (D : Fin n → 𝒳 × 𝒴) (α : ℝ) (x : 𝒳) : Set 𝒴 :=
  {y : 𝒴 | ((dist y (mHat x) - rHat x : ℝ) : WithTop ℝ) ≤
    splitConformalQuantile (fun i ↦ dist (D i).2 (mHat (D i).1) - rHat (D i).1) (1 - α)}

/-- Unfolding identity for `conformalizedRadiusSet`. -/
lemma conformalizedRadiusSet_def {n : ℕ} (mHat : 𝒳 → 𝒴) (rHat : 𝒳 → ℝ)
    (D : Fin n → 𝒳 × 𝒴) (α : ℝ) (x : 𝒳) :
    conformalizedRadiusSet mHat rHat D α x =
      {y : 𝒴 | ((dist y (mHat x) - rHat x : ℝ) : WithTop ℝ) ≤
        splitConformalQuantile (fun i ↦ dist (D i).2 (mHat (D i).1) - rHat (D i).1) (1 - α)} :=
  rfl

/-- Membership characterization for `conformalizedRadiusSet`. -/
@[simp, grind =]
lemma mem_conformalizedRadiusSet_iff {n : ℕ} (mHat : 𝒳 → 𝒴) (rHat : 𝒳 → ℝ)
    (D : Fin n → 𝒳 × 𝒴) (α : ℝ) (x : 𝒳) (y : 𝒴) :
    y ∈ conformalizedRadiusSet mHat rHat D α x ↔
      ((dist y (mHat x) - rHat x : ℝ) : WithTop ℝ) ≤
        splitConformalQuantile (fun i ↦ dist (D i).2 (mHat (D i).1) - rHat (D i).1) (1 - α) :=
  Iff.rfl

/-- Whenever $n \ge 1$ and $(n + 1)(1 - \alpha) \le n$, `conformalizedRadiusSet` is the closed
metric ball centered at $\widehat{m}(x)$ of additive calibrated radius
$\widehat{r}(x) + \hat{q}_{\frac{n + 1}{n}(1 - \alpha)}(S_0, \dots, S_{n - 1})$. -/
theorem conformalizedRadiusSet_eq_closedBall {n : ℕ} [NeZero n] (mHat : 𝒳 → 𝒴) (rHat : 𝒳 → ℝ)
    (D : Fin n → 𝒳 × 𝒴) {α : ℝ} (hα : ((n : ℝ) + 1) * (1 - α) ≤ (n : ℝ)) (x : 𝒳) :
    conformalizedRadiusSet mHat rHat D α x =
      Metric.closedBall (mHat x)
        (rHat x + fintypeEmpiricalQuantile (fun i ↦ dist (D i).2 (mHat (D i).1) - rHat (D i).1)
          (((n : ℝ) + 1) / (n : ℝ) * (1 - α))) := by
  ext y
  rw [mem_conformalizedRadiusSet_iff, splitConformalQuantile_eq_coe _ hα, WithTop.coe_le_coe,
    sub_le_iff_le_add', Metric.mem_closedBall]

/-- Whenever $n < (n + 1)(1 - \alpha)$, `conformalizedRadiusSet` equals the entire response space
`Set.univ`. -/
theorem conformalizedRadiusSet_eq_univ {n : ℕ} (mHat : 𝒳 → 𝒴) (rHat : 𝒳 → ℝ)
    (D : Fin n → 𝒳 × 𝒴) {α : ℝ} (hα : (n : ℝ) < ((n : ℝ) + 1) * (1 - α)) (x : 𝒳) :
    conformalizedRadiusSet mHat rHat D α x = Set.univ := by
  ext y
  rw [mem_conformalizedRadiusSet_iff, splitConformalQuantile_eq_top _ hα]
  simp

/-- **Fixed-model conformalized signed-residual coverage theorem**: for fixed measurable
$\widehat{m} : \mathcal{X} \to \mathcal{Y}$ and $\widehat{r} : \mathcal{X} \to \mathbb{R}$,
measurable exchangeable calibration and test pairs
$Z : \mathrm{Fin}(n + 1) \to \Omega \to \mathcal{X} \times \mathcal{Y}$, and any
$\alpha \in [0, 1]$, `conformalizedRadiusSet` achieves coverage at least $1 - \alpha$. -/
theorem conformalizedRadiusSet_coverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [SecondCountableTopology 𝒴] {n : ℕ}
    {mHat : 𝒳 → 𝒴} (hmHat : Measurable mHat)
    {rHat : 𝒳 → ℝ} (hrHat : Measurable rHat)
    {Z : Fin (n + 1) → Ω → 𝒳 × 𝒴} (hZ : ∀ i, Measurable (Z i))
    (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | (Z (Fin.last n) ω).2 ∈
      conformalizedRadiusSet mHat rHat (fun i : Fin n ↦ Z i.castSucc ω) α
        (Z (Fin.last n) ω).1} := by
  have hf : Measurable (fun p : 𝒳 × 𝒴 ↦ dist p.2 (mHat p.1) - rHat p.1) :=
    (measurable_snd.dist (hmHat.comp measurable_fst)).sub (hrHat.comp measurable_fst)
  exact splitConformal_coverage (fun i ↦ hf.comp (hZ i))
    (exchangeableFamily_of_comp hZ hexch hf) hα

/-- Tie-free coverage upper bound for `conformalizedRadiusSet` with fixed measurable
$\widehat{m}$ and $\widehat{r}$. -/
theorem conformalizedRadiusSet_coverage_le_of_ae_ne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [SecondCountableTopology 𝒴] {n : ℕ}
    {mHat : 𝒳 → 𝒴} (hmHat : Measurable mHat)
    {rHat : 𝒳 → ℝ} (hrHat : Measurable rHat)
    {Z : Fin (n + 1) → Ω → 𝒳 × 𝒴} (hZ : ∀ i, Measurable (Z i))
    (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    (hties : ∀ i j : Fin (n + 1), i ≠ j →
      μ {ω | dist (Z i ω).2 (mHat (Z i ω).1) - rHat (Z i ω).1 =
        dist (Z j ω).2 (mHat (Z j ω).1) - rHat (Z j ω).1} = 0)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    μ.real {ω | (Z (Fin.last n) ω).2 ∈
        conformalizedRadiusSet mHat rHat (fun i : Fin n ↦ Z i.castSucc ω) α
          (Z (Fin.last n) ω).1} ≤
      1 - α + ((n : ℝ) + 1)⁻¹ := by
  have hf : Measurable (fun p : 𝒳 × 𝒴 ↦ dist p.2 (mHat p.1) - rHat p.1) :=
    (measurable_snd.dist (hmHat.comp measurable_fst)).sub (hrHat.comp measurable_fst)
  exact splitConformal_coverage_le_of_ae_ne (fun i ↦ hf.comp (hZ i))
    (exchangeableFamily_of_comp hZ hexch hf) hties hα

/-- **Unconditional conformalized signed-residual coverage theorem (product-measure form)**: if
preliminary estimators $\widehat{m} : \Omega_1 \to \mathcal{X} \to \mathcal{Y}$ and
$\widehat{r} : \Omega_1 \to \mathcal{X} \to \mathbb{R}$ are jointly measurable on $(\Omega_1,
\mu_1)$ and $Z : \mathrm{Fin}(n + 1) \to \Omega_2 \to \mathcal{X} \times \mathcal{Y}$ is
measurable and exchangeable on $(\Omega_2, \mu_2)$, then under $\mu_1 \otimes \mu_2$, for every
$\alpha \in [0, 1]$, `conformalizedRadiusSet` achieves marginal coverage at least $1 - \alpha$. -/
theorem conformalizedRadius_coverage {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [SecondCountableTopology 𝒴] {n : ℕ}
    {mHat : Ω₁ → 𝒳 → 𝒴} (hmHat : Measurable (Function.uncurry mHat))
    {rHat : Ω₁ → 𝒳 → ℝ} (hrHat : Measurable (Function.uncurry rHat))
    {Z : Fin (n + 1) → Ω₂ → 𝒳 × 𝒴} (hZ : ∀ i, Measurable (Z i))
    (hexch : TauCeti.Probability.ExchangeableFamily μ₂ Z)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ (μ₁.prod μ₂).real
      {ω : Ω₁ × Ω₂ | (Z (Fin.last n) ω.2).2 ∈
        conformalizedRadiusSet (mHat ω.1) (rHat ω.1) (fun i : Fin n ↦ Z i.castSucc ω.2) α
          (Z (Fin.last n) ω.2).1} := by
  let S : Fin (n + 1) → Ω₁ × Ω₂ → ℝ :=
    fun i ω ↦ dist (Z i ω.2).2 (mHat ω.1 (Z i ω.2).1) - rHat ω.1 (Z i ω.2).1
  have hS_meas : ∀ i, Measurable (S i) := fun i ↦
    ((measurable_snd.comp ((hZ i).comp measurable_snd)).dist
      (hmHat.comp (measurable_fst.prodMk (measurable_fst.comp ((hZ i).comp measurable_snd))))).sub
      (hrHat.comp (measurable_fst.prodMk (measurable_fst.comp ((hZ i).comp measurable_snd))))
  set E : Set (Ω₁ × Ω₂) :=
    {ω : Ω₁ × Ω₂ | (Z (Fin.last n) ω.2).2 ∈
      conformalizedRadiusSet (mHat ω.1) (rHat ω.1) (fun i : Fin n ↦ Z i.castSucc ω.2) α
        (Z (Fin.last n) ω.2).1}
  have hE_meas : MeasurableSet E := measurableSet_le_splitConformalQuantile hS_meas (1 - α)
  have hslice : ∀ ω₁ : Ω₁, ENNReal.ofReal (1 - α) ≤ μ₂ (Prod.mk ω₁ ⁻¹' E) := by
    intro ω₁
    have hm_slice : Measurable (mHat ω₁) := hmHat.comp (measurable_const.prodMk measurable_id)
    have hr_slice : Measurable (rHat ω₁) := hrHat.comp (measurable_const.prodMk measurable_id)
    have hcov := conformalizedRadiusSet_coverage hm_slice hr_slice hZ hexch hα
    rw [Measure.real, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ₂ _)] at hcov
    exact hcov
  have hprod_ge : ENNReal.ofReal (1 - α) ≤ (μ₁.prod μ₂) E := by
    rw [Measure.prod_apply hE_meas]
    calc ENNReal.ofReal (1 - α)
        = ∫⁻ _ : Ω₁, ENNReal.ofReal (1 - α) ∂μ₁ := by simp
      _ ≤ ∫⁻ ω₁, μ₂ (Prod.mk ω₁ ⁻¹' E) ∂μ₁ := lintegral_mono hslice
  rw [Measure.real, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (μ₁.prod μ₂) _)]
  exact hprod_ge

/-- **Unconditional conformalized signed-residual coverage theorem (single-space independent-split
form)**: on a single probability space $(\Omega, \mu)$, if the preliminary splits
$D_{\mathrm{pre}} : \Omega \to \Theta$ (on which $\widehat{m}$ and $\widehat{r}$ are fitted) are
independent of the exchangeable calibration and test sample
$Z : \mathrm{Fin}(n + 1) \to \Omega \to \mathcal{X} \times \mathcal{Y}$, then for every
$\alpha \in [0, 1]$, `conformalizedRadiusSet` achieves marginal coverage at least $1 - \alpha$. -/
theorem conformalizedRadius_coverage_of_indepFun {Ω Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [SecondCountableTopology 𝒴] {n : ℕ}
    {D_pre : Ω → Θ} (hD : Measurable D_pre)
    {mHat : Θ → 𝒳 → 𝒴} (hmHat : Measurable (Function.uncurry mHat))
    {rHat : Θ → 𝒳 → ℝ} (hrHat : Measurable (Function.uncurry rHat))
    {Z : Fin (n + 1) → Ω → 𝒳 × 𝒴} (hZ : ∀ i, Measurable (Z i))
    (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    (hindep : IndepFun D_pre (fun ω i ↦ Z i ω) μ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | (Z (Fin.last n) ω).2 ∈
      conformalizedRadiusSet (mHat (D_pre ω)) (rHat (D_pre ω))
        (fun i : Fin n ↦ Z i.castSucc ω) α (Z (Fin.last n) ω).1} := by
  have hZ_joint : Measurable (fun ω i ↦ Z i ω) := measurable_pi_iff.mpr hZ
  have hμ₁ : IsProbabilityMeasure (μ.map D_pre) := isProbabilityMeasure_of_map hD
  have hμ₂ : IsProbabilityMeasure (μ.map (fun ω i ↦ Z i ω)) :=
    isProbabilityMeasure_of_map hZ_joint
  have hexch_map := exchangeableFamily_id_map hZ hexch
  let S : Fin (n + 1) → Θ × (Fin (n + 1) → 𝒳 × 𝒴) → ℝ :=
    fun i p ↦ dist (p.2 i).2 (mHat p.1 (p.2 i).1) - rHat p.1 (p.2 i).1
  have hS_meas : ∀ i, Measurable (S i) := fun i ↦
    ((measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)).dist
      (hmHat.comp (measurable_fst.prodMk
        (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))))).sub
      (hrHat.comp (measurable_fst.prodMk
        (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))))
  set E : Set (Θ × (Fin (n + 1) → 𝒳 × 𝒴)) :=
    {p | (p.2 (Fin.last n)).2 ∈
      conformalizedRadiusSet (mHat p.1) (rHat p.1)
        (fun i : Fin n ↦ p.2 i.castSucc) α (p.2 (Fin.last n)).1}
  have hE_meas : MeasurableSet E := measurableSet_le_splitConformalQuantile hS_meas (1 - α)
  have hmap_prod : μ.map (fun ω ↦ (D_pre ω, fun i ↦ Z i ω)) =
      (μ.map D_pre).prod (μ.map (fun ω i ↦ Z i ω)) :=
    hindep.map_prod_eq_prod_map_map hD.aemeasurable hZ_joint.aemeasurable
  have hpre : (fun ω ↦ (D_pre ω, fun i ↦ Z i ω)) ⁻¹' E =
      {ω | (Z (Fin.last n) ω).2 ∈
        conformalizedRadiusSet (mHat (D_pre ω)) (rHat (D_pre ω))
          (fun i : Fin n ↦ Z i.castSucc ω) α (Z (Fin.last n) ω).1} := rfl
  rw [← hpre, ← map_measureReal_apply (hD.prodMk hZ_joint) hE_meas, hmap_prod]
  exact conformalizedRadius_coverage hmHat hrHat (fun i ↦ measurable_pi_apply i) hexch_map hα

end ConformalizedRadius

/-! ### 4. Uninflated Split Empirical Quantile Bound and Sharp Counterexample -/

section UninflatedSplit

/-- Finite-sample coverage lower bound for the uninflated split empirical quantile: for any
$n_2 \ge 1$, any measurable exchangeable real scores $(R_0, \dots, R_{n_2})$, and any
$\alpha \in [0, 1]$,
$$\frac{n_2}{n_2 + 1}(1 - \alpha) \le
\mu(\{R_{n_2} \le \hat{q}_{1 - \alpha}(R_0, \dots, R_{n_2 - 1})\}).$$ -/
theorem uninflated_split_coverage_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n₂ : ℕ} [NeZero n₂] {R : Fin (n₂ + 1) → Ω → ℝ}
    (hR : ∀ i, Measurable (R i)) (hexch : TauCeti.Probability.ExchangeableFamily μ R)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ((n₂ : ℝ) / ((n₂ : ℝ) + 1)) * (1 - α) ≤
      μ.real {ω | R (Fin.last n₂) ω ≤
        fintypeEmpiricalQuantile (fun i : Fin n₂ ↦ R i.castSucc ω) (1 - α)} := by
  have hn_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (NeZero.pos n₂)
  have hnp_pos : (0 : ℝ) < (n₂ : ℝ) + 1 := by positivity
  set u : ℝ := ((n₂ : ℝ) / ((n₂ : ℝ) + 1)) * (1 - α)
  have hu_le : ((n₂ : ℝ) + 1) * u ≤ (n₂ : ℝ) := by
    have hmul : ((n₂ : ℝ) + 1) * u = (n₂ : ℝ) * (1 - α) := by
      dsimp [u]
      field_simp
    rw [hmul]
    nlinarith [hα.1]
  have hu_scale : ((n₂ : ℝ) + 1) / (n₂ : ℝ) * u = 1 - α := by
    dsimp [u]
    field_simp
  have hα_eff : 1 - u ∈ Set.Icc (0 : ℝ) 1 := by
    have hu_nonneg : 0 ≤ u := mul_nonneg (by positivity) (by linarith [hα.2])
    have hu_le_one : u ≤ 1 := by
      calc u ≤ 1 * (1 - α) :=
            mul_le_mul_of_nonneg_right ((div_le_one hnp_pos).mpr (by linarith))
              (by linarith [hα.2])
        _ = 1 - α := one_mul _
        _ ≤ 1 := by linarith [hα.1]
    exact ⟨by linarith, by linarith⟩
  have hset : {ω | R (Fin.last n₂) ω ≤
      fintypeEmpiricalQuantile (fun i : Fin n₂ ↦ R i.castSucc ω) (1 - α)} =
      {ω | (R (Fin.last n₂) ω : WithTop ℝ) ≤
        splitConformalQuantile (fun i : Fin n₂ ↦ R i.castSucc ω) u} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [splitConformalQuantile_eq_coe _ hu_le, hu_scale, WithTop.coe_le_coe]
  rw [hset]
  have hcov := splitConformal_coverage hR hexch hα_eff
  rwa [sub_sub_cancel] at hcov

/-- Exact finite-sample coverage formula for the uninflated split empirical quantile under
exchangeability and zero pairwise tie probability: for any $n_2 \ge 1$ and $\alpha \in [0, 1)$,
$$\mu(\{R_{n_2} \le \hat{q}_{1 - \alpha}(R_0, \dots, R_{n_2 - 1})\}) =
\frac{\lceil n_2 (1 - \alpha) \rceil}{n_2 + 1}.$$ -/
theorem uninflated_split_coverage_eq_of_ae_ne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n₂ : ℕ} [NeZero n₂] {R : Fin (n₂ + 1) → Ω → ℝ}
    (hR : ∀ i, Measurable (R i)) (hexch : TauCeti.Probability.ExchangeableFamily μ R)
    (hties : ∀ i j : Fin (n₂ + 1), i ≠ j → μ {ω | R i ω = R j ω} = 0)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    μ.real {ω | R (Fin.last n₂) ω ≤
        fintypeEmpiricalQuantile (fun i : Fin n₂ ↦ R i.castSucc ω) (1 - α)} =
      (⌈(n₂ : ℝ) * (1 - α)⌉₊ : ℝ) / ((n₂ : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (NeZero.pos n₂)
  have hnp_pos : (0 : ℝ) < (n₂ : ℝ) + 1 := by positivity
  set u : ℝ := ((n₂ : ℝ) / ((n₂ : ℝ) + 1)) * (1 - α)
  have hu_mul : ((n₂ : ℝ) + 1) * u = (n₂ : ℝ) * (1 - α) := by
    dsimp [u]
    field_simp
  have hu_le : ((n₂ : ℝ) + 1) * u ≤ (n₂ : ℝ) := by
    rw [hu_mul]
    nlinarith [hα.1]
  have hu_scale : ((n₂ : ℝ) + 1) / (n₂ : ℝ) * u = 1 - α := by
    dsimp [u]
    field_simp
  have hα_eff : 1 - u ∈ Set.Ico (0 : ℝ) 1 := by
    have hu_pos : 0 < u := mul_pos (by positivity) (by linarith [hα.2])
    have hu_le_one : u ≤ 1 := by
      calc u ≤ 1 * (1 - α) :=
            mul_le_mul_of_nonneg_right ((div_le_one hnp_pos).mpr (by linarith))
              (by linarith [hα.2])
        _ = 1 - α := one_mul _
        _ ≤ 1 := by linarith [hα.1]
    exact ⟨by linarith, by linarith⟩
  have hset : {ω | R (Fin.last n₂) ω ≤
      fintypeEmpiricalQuantile (fun i : Fin n₂ ↦ R i.castSucc ω) (1 - α)} =
      {ω | (R (Fin.last n₂) ω : WithTop ℝ) ≤
        splitConformalQuantile (fun i : Fin n₂ ↦ R i.castSucc ω) (1 - (1 - u))} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [sub_sub_cancel, splitConformalQuantile_eq_coe _ hu_le, hu_scale, WithTop.coe_le_coe]
  rw [hset, splitConformal_coverage_eq_of_ae_ne hR hexch hties hα_eff, sub_sub_cancel, hu_mul]

private lemma measure_eq_zero_of_pi_noAtoms {κ : Type*} [Fintype κ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ x : ℝ, ν {x} = 0)
    {i j : κ} (hij : i ≠ j) :
    (Measure.pi fun _ : κ ↦ ν) {ω | ω i = ω j} = 0 := by
  have hindep : IndepFun (fun ω : κ → ℝ ↦ ω i) (fun ω : κ → ℝ ↦ ω j)
      (Measure.pi fun _ : κ ↦ ν) :=
    (iIndepFun_pi (X := fun _ : κ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).indepFun hij
  have hmap : (Measure.pi fun _ : κ ↦ ν).map (fun ω : κ → ℝ ↦ (ω i, ω j)) = ν.prod ν := by
    rw [hindep.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : κ ↦ ν) i).map_eq,
      (measurePreserving_eval (fun _ : κ ↦ ν) j).map_eq]
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hpre : (fun ω : κ → ℝ ↦ (ω i, ω j)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} =
      {ω | ω i = ω j} := rfl
  rw [← hpre, ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hdiag,
    hmap, Measure.prod_apply hdiag]
  have hzero : ∀ x : ℝ, ν (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    intro x
    have hslice : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      ext y
      simp [eq_comm]
    rw [hslice, hν x]
  simp_rw [hzero]
  simp

/-- Sharp counterexample for the uninflated split empirical quantile: for three i.i.d.
$\mathrm{Uniform}(0, 1)$ scores ($n_2 = 2$ calibration scores and one test score) at nominal level
$\alpha = 1 / 2$, the uninflated empirical quantile achieves coverage exactly $1 / 3 < 1 - 1 / 2$,
attaining the lower bound $\frac{n_2}{n_2 + 1}(1 - \alpha)$ with equality. -/
theorem uninflated_split_coverage_uniform_fin3 :
    (Measure.pi fun _ : Fin 3 ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)).real
      {ω : Fin 3 → ℝ | ω (Fin.last 2) ≤
        fintypeEmpiricalQuantile (fun i : Fin 2 ↦ ω i.castSucc) (1 - 1 / 2)} = 1 / 3 := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hν_atoms : ∀ x : ℝ, ν {x} = 0 := fun x ↦
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (by simp))
  let μ : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ ν
  have hindep : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i) μ :=
    iIndepFun_pi (X := fun _ : Fin 3 ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hident : ∀ i : Fin 3,
      IdentDistrib (fun ω : Fin 3 → ℝ ↦ ω i) (fun ω : Fin 3 → ℝ ↦ ω 0) μ μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [(measurePreserving_eval (fun _ : Fin 3 ↦ ν) i).map_eq,
        (measurePreserving_eval (fun _ : Fin 3 ↦ ν) 0).map_eq]⟩
  have hexch :
      TauCeti.Probability.ExchangeableFamily μ (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i) :=
    (TauCeti.Probability.MixedIIDWith.of_iIndepFun_identDistrib_at 0 hindep
      hident).exchangeableFamily
  have hties : ∀ i j : Fin 3, i ≠ j → μ {ω | ω i = ω j} = 0 := fun i j hij ↦
    measure_eq_zero_of_pi_noAtoms ν hν_atoms hij
  have heq := uninflated_split_coverage_eq_of_ae_ne (n₂ := 2) (μ := μ)
    (fun i ↦ measurable_pi_apply i) hexch hties (α := (1 / 2 : ℝ)) (by norm_num)
  have hval :
      (⌈((2 : ℕ) : ℝ) * (1 - (1 / 2 : ℝ))⌉₊ : ℝ) / (((2 : ℕ) : ℝ) + 1) = 1 / 3 := by
    have hmul : ((2 : ℕ) : ℝ) * (1 - (1 / 2 : ℝ)) = (1 : ℕ) := by norm_num
    rw [hmul, Nat.ceil_natCast]
    norm_num
  exact heq.trans hval

/-- Existential witness that the uninflated split empirical quantile can strictly under-cover the
nominal $1 - \alpha$ target: there exists an i.i.d. continuous real law on $\mathbb{R}^3$ (three
i.i.d. $\mathrm{Uniform}(0, 1)$ scores with $n_2 = 2$ and $\alpha = 1 / 2$) whose uninflated split
conformal coverage is strictly below $1 - 1 / 2$, equal to $1 / 3$. -/
theorem exists_uninflated_split_coverage_lt :
    ∃ (μ : Measure (Fin 3 → ℝ)) (_ : IsProbabilityMeasure μ),
      iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i) μ ∧
      (∀ i : Fin 3, IdentDistrib (fun ω : Fin 3 → ℝ ↦ ω i) (fun ω : Fin 3 → ℝ ↦ ω 0) μ μ) ∧
      μ.real {ω | ω (Fin.last 2) ≤
        fintypeEmpiricalQuantile (fun i : Fin 2 ↦ ω i.castSucc) (1 - 1 / 2)} = 1 / 3 ∧
      μ.real {ω | ω (Fin.last 2) ≤
        fintypeEmpiricalQuantile (fun i : Fin 2 ↦ ω i.castSucc) (1 - 1 / 2)} < 1 - 1 / 2 := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let μ : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ ν
  refine ⟨μ, inferInstance,
    iIndepFun_pi (X := fun _ : Fin 3 ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id,
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [(measurePreserving_eval (fun _ : Fin 3 ↦ ν) i).map_eq,
        (measurePreserving_eval (fun _ : Fin 3 ↦ ν) 0).map_eq]⟩,
    uninflated_split_coverage_uniform_fin3, ?_⟩
  rw [uninflated_split_coverage_uniform_fin3]
  norm_num

end UninflatedSplit

end ProbabilityTheory
