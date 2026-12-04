module

public import PaperLib.Probability.RandomWalk.AdditiveCocycle
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Action Convolution and Stationary Probability Measures for Random Walks

This module develops minimal-hypothesis `[MeasurableSMul₂ G X]` foundations for random-walk
action convolution and stationary probability measures on measurable $G$-spaces, building on
`ProbabilityTheory.actionConv`, `ProbabilityTheory.IsActionStationary`, and
`ProbabilityTheory.prefixProd`, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Action convolution** $\mu * \nu = (\mu \times \nu)_* ((g, x) \mapsto g \cdot x)$: zero laws
   (`actionConv_zero_left`, `actionConv_zero_right`), Tonelli evaluation (`actionConv_apply`),
   right additivity (`actionConv_add_right`), right scalar homogeneity (`actionConv_smul_right`),
   Dirac unit law (`actionConv_dirac_one`), and probability preservation
   (`isProbabilityMeasure_actionConv_of_measurableSMul2`).
2. **Stationary and extremal ergodic stationary probability measures**: convexity of the stationary
   cone (`isActionStationary_convex_combo`, `isProbabilityMeasure_convex_combo`),
   `supportSubgroup`, invariance-to-stationarity bridges
   (`isActionStationary_of_smulInvariantMeasure`,
   `isActionStationary_of_supportSubgroup_invariant`), and extremal ergodicity
   (`IsErgodicStationaryMeasure`).
3. **Empirical random-walk Cesàro measures and bundled carrier**: `empiricalWalkMeasure`,
   `empiricalWalkMeasure_apply`, `isProbabilityMeasure_empiricalWalkMeasure`, and
   `StationaryRandomWalk`.

## Main definitions

- `PaperLib.Dynamics.BenoistQuint.supportSubgroup`
- `PaperLib.Dynamics.BenoistQuint.IsErgodicStationaryMeasure`
- `PaperLib.Dynamics.BenoistQuint.empiricalWalkMeasure`
- `PaperLib.Dynamics.BenoistQuint.StationaryRandomWalk`

## Main results

- `PaperLib.Dynamics.BenoistQuint.actionConv_zero_left`
- `PaperLib.Dynamics.BenoistQuint.actionConv_zero_right`
- `PaperLib.Dynamics.BenoistQuint.actionConv_apply`
- `PaperLib.Dynamics.BenoistQuint.actionConv_add_right`
- `PaperLib.Dynamics.BenoistQuint.actionConv_smul_right`
- `PaperLib.Dynamics.BenoistQuint.actionConv_dirac_one`
- `PaperLib.Dynamics.BenoistQuint.isProbabilityMeasure_actionConv_of_measurableSMul2`
- `PaperLib.Dynamics.BenoistQuint.isActionStationary_convex_combo`
- `PaperLib.Dynamics.BenoistQuint.isProbabilityMeasure_convex_combo`
- `PaperLib.Dynamics.BenoistQuint.supportSubgroup_le`
- `PaperLib.Dynamics.BenoistQuint.subset_supportSubgroup`
- `PaperLib.Dynamics.BenoistQuint.isActionStationary_of_smulInvariantMeasure`
- `PaperLib.Dynamics.BenoistQuint.isActionStationary_of_supportSubgroup_invariant`
- `PaperLib.Dynamics.BenoistQuint.isErgodicStationaryMeasure_iff`
- `PaperLib.Dynamics.BenoistQuint.IsErgodicStationaryMeasure.isProbabilityMeasure`
- `PaperLib.Dynamics.BenoistQuint.IsErgodicStationaryMeasure.isActionStationary`
- `PaperLib.Dynamics.BenoistQuint.empiricalWalkMeasure_apply`
- `PaperLib.Dynamics.BenoistQuint.isProbabilityMeasure_empiricalWalkMeasure`

## References

* Y. Benoist and J.-F. Quint, *Mesures stationnaires et fermés invariants des espaces homogènes*,
  Ann. of Math. (2) 174 (2011), no. 2, 1111–1162.
* Y. Benoist and J.-F. Quint, *Random Walks on Reductive Groups*, Springer, Cham, 2016.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace PaperLib.Dynamics.BenoistQuint

/-- Left zero law $0 * \nu = 0$ for `ProbabilityTheory.actionConv`. -/
theorem actionConv_zero_left {G X : Type*} [MeasurableSpace G] [MeasurableSpace X] [SMul G X]
    (ν : Measure X) : ProbabilityTheory.actionConv (0 : Measure G) ν = 0 := by
  simp [ProbabilityTheory.actionConv_def]

/-- Right zero law $\mu * 0 = 0$ for `ProbabilityTheory.actionConv`. -/
theorem actionConv_zero_right {G X : Type*} [MeasurableSpace G] [MeasurableSpace X] [SMul G X]
    (μ : Measure G) : ProbabilityTheory.actionConv μ (0 : Measure X) = 0 := by
  simp [ProbabilityTheory.actionConv_def]

/-- Tonelli evaluation formula $(\mu * \nu)(s) = \int_G \nu(g^{-1} s)\, d\mu(g)$ for measurable
sets $s \subseteq X$ under a jointly measurable action. -/
theorem actionConv_apply {G X : Type*} [MeasurableSpace G] [MeasurableSpace X] [SMul G X]
    [MeasurableSMul₂ G X] (μ : Measure G) (ν : Measure X) [SFinite ν]
    {s : Set X} (hs : MeasurableSet s) :
    ProbabilityTheory.actionConv μ ν s = ∫⁻ g, ν ((g • ·) ⁻¹' s) ∂μ := by
  have hact : Measurable (fun p : G × X ↦ p.1 • p.2) := measurable_smul
  rw [ProbabilityTheory.actionConv_def, Measure.map_apply hact hs,
    Measure.prod_apply (hs.preimage hact)]
  rfl

/-- Right additivity $\mu * (\nu_1 + \nu_2) = \mu * \nu_1 + \mu * \nu_2$ for $\sigma$-finite
measures under a jointly measurable action. -/
theorem actionConv_add_right {G X : Type*} [MeasurableSpace G] [MeasurableSpace X] [SMul G X]
    [MeasurableSMul₂ G X] (μ : Measure G) [SFinite μ] (ν₁ ν₂ : Measure X) [SFinite ν₁]
    [SFinite ν₂] :
    ProbabilityTheory.actionConv μ (ν₁ + ν₂) =
      ProbabilityTheory.actionConv μ ν₁ + ProbabilityTheory.actionConv μ ν₂ := by
  have hact : Measurable (fun p : G × X ↦ p.1 • p.2) := measurable_smul
  ext s hs
  rw [ProbabilityTheory.actionConv_def, Measure.prod_add, Measure.map_apply hact hs,
    FunLike.coe_add, Pi.add_apply, FunLike.coe_add, Pi.add_apply,
    ProbabilityTheory.actionConv_def, Measure.map_apply hact hs,
    ProbabilityTheory.actionConv_def, Measure.map_apply hact hs]

/-- Right scalar homogeneity $\mu * (c \cdot \nu) = c \cdot (\mu * \nu)$. -/
theorem actionConv_smul_right {G X : Type*} [MeasurableSpace G] [MeasurableSpace X] [SMul G X]
    [MeasurableSMul₂ G X] (μ : Measure G) (c : ℝ≥0∞) (ν : Measure X) [SFinite ν] :
    ProbabilityTheory.actionConv μ (c • ν) = c • ProbabilityTheory.actionConv μ ν := by
  have hact : Measurable (fun p : G × X ↦ p.1 • p.2) := measurable_smul
  ext s hs
  rw [actionConv_apply μ (c • ν) hs, smul_apply, actionConv_apply μ ν hs, smul_eq_mul]
  simp only [smul_apply, smul_eq_mul]
  exact lintegral_const_mul c (measurable_measure_prodMk_left (hs.preimage hact))

/-- Dirac unit law $\delta_1 * \nu = \nu$ for a monoid action under `[MeasurableSMul₂ G X]`. -/
theorem actionConv_dirac_one {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
    [Monoid G] [MulAction G X] [MeasurableSMul₂ G X] (ν : Measure X) [SFinite ν] :
    ProbabilityTheory.actionConv (Measure.dirac (1 : G)) ν = ν := by
  have hact : Measurable (fun p : G × X ↦ p.1 • p.2) := measurable_smul
  have hmk : Measurable (Prod.mk (1 : G) : X → G × X) :=
    Measurable.prodMk measurable_const measurable_id
  rw [ProbabilityTheory.actionConv_def, Measure.dirac_prod, Measure.map_map hact hmk]
  have hid : ((fun p : G × X ↦ p.1 • p.2) ∘ Prod.mk (1 : G)) = id := by
    ext x; simp [one_smul]
  rw [hid, Measure.map_id]

/-- Action convolution of two probability measures is a probability measure under a jointly
measurable action. -/
theorem isProbabilityMeasure_actionConv_of_measurableSMul2 {G X : Type*} [MeasurableSpace G]
    [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X] (μ : Measure G) [IsProbabilityMeasure μ]
    (ν : Measure X) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ProbabilityTheory.actionConv μ ν) := by
  refine ⟨?_⟩
  rw [actionConv_apply μ ν MeasurableSet.univ]
  simp

/-- Convexity of the stationary measure cone: any affine combination
$t \nu_1 + (1 - t) \nu_2$ of $\mu$-stationary $\sigma$-finite measures is $\mu$-stationary. -/
theorem isActionStationary_convex_combo {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
    [SMul G X] [MeasurableSMul₂ G X] {μ : Measure G} [SFinite μ]
    {ν₁ ν₂ : Measure X} [SFinite ν₁] [SFinite ν₂]
    (h₁ : ProbabilityTheory.IsActionStationary μ ν₁)
    (h₂ : ProbabilityTheory.IsActionStationary μ ν₂) (t : ℝ) :
    ProbabilityTheory.IsActionStationary μ
      (ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂) := by
  rw [ProbabilityTheory.isActionStationary_iff] at h₁ h₂ ⊢
  rw [actionConv_add_right, actionConv_smul_right, actionConv_smul_right, h₁, h₂]

/-- Convex combination of two probability measures with $0 \le t \le 1$ is a probability
measure. -/
theorem isProbabilityMeasure_convex_combo {X : Type*} [MeasurableSpace X]
    (ν₁ ν₂ : Measure X) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1), add_sub_cancel, ENNReal.ofReal_one]

/-- Every $G$-invariant $\sigma$-finite measure $\nu$ is $\mu$-stationary for any probability
measure $\mu$ on $G$. -/
theorem isActionStationary_of_smulInvariantMeasure {G X : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]
    (μ : Measure G) [IsProbabilityMeasure μ] (ν : Measure X) [SFinite ν]
    [SMulInvariantMeasure G X ν] :
    ProbabilityTheory.IsActionStationary μ ν := by
  rw [ProbabilityTheory.isActionStationary_iff]
  ext s hs
  rw [actionConv_apply μ ν hs]
  have hinv : ∀ g : G, ν ((g • ·) ⁻¹' s) = ν s := fun g ↦ measure_preimage_smul ν g s
  simp_rw [hinv]
  simp

/-- Subgroup $\Gamma_\mu = \langle \mathrm{supp}(\mu) \rangle \le G$ generated by the topological
support of $\mu$. -/
@[expose] def supportSubgroup {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) : Subgroup G :=
  Subgroup.closure (Measure.support μ)

/-- Universal characterization of `supportSubgroup μ`: $\Gamma_\mu \le H \iff
\mathrm{supp}(\mu) \subseteq H$. -/
theorem supportSubgroup_le {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure G} {H : Subgroup G} :
    supportSubgroup μ ≤ H ↔ Measure.support μ ⊆ (H : Set G) :=
  Subgroup.closure_le H

/-- Every point of `Measure.support μ` belongs to `supportSubgroup μ`. -/
theorem subset_supportSubgroup {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) : Measure.support μ ⊆ (supportSubgroup μ : Set G) :=
  Subgroup.subset_closure

/-- Every $\Gamma_\mu$-invariant $\sigma$-finite measure $\nu$ is $\mu$-stationary whenever $\mu$
is a probability measure on a second-countable topological group $G$ equipped with a measurable
space (without requiring Borel compatibility). -/
theorem isActionStationary_of_supportSubgroup_invariant
    {G X : Type*} [Group G] [TopologicalSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [MeasurableSpace X]
    [MulAction G X] [MeasurableSMul₂ G X]
    (μ : Measure G) [IsProbabilityMeasure μ] (ν : Measure X) [SFinite ν]
    [SMulInvariantMeasure (supportSubgroup μ) X ν] :
    ProbabilityTheory.IsActionStationary μ ν := by
  rw [ProbabilityTheory.isActionStationary_iff]
  ext s hs
  rw [actionConv_apply μ ν hs]
  have hae_supp : ∀ᵐ g ∂μ, g ∈ Measure.support μ := μ.support_mem_ae
  have hcongr : (fun g : G ↦ ν ((g • ·) ⁻¹' s)) =ᵐ[μ] fun _ ↦ ν s := by
    filter_upwards [hae_supp] with g hg
    exact measure_preimage_smul ν (⟨g, subset_supportSubgroup μ hg⟩ : supportSubgroup μ) s
  rw [lintegral_congr_ae hcongr]
  simp

/-- Extremal characterization of $\mu$-ergodic stationary probability measures in
$\mathcal{P}_\mu(X) = \{\nu \in \mathcal{P}(X) : \mu * \nu = \nu\}$ (Benoist–Quint 2016,
Definition 2.3 and Lemma 2.4). -/
def IsErgodicStationaryMeasure {G X : Type*} [MeasurableSpace G] [MeasurableSpace X] [SMul G X]
    (μ : Measure G) (ν : Measure X) : Prop :=
  IsProbabilityMeasure ν ∧ ProbabilityTheory.IsActionStationary μ ν ∧
    ∀ (ν₁ ν₂ : Measure X) (t : ℝ),
      IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
      ProbabilityTheory.IsActionStationary μ ν₁ → ProbabilityTheory.IsActionStationary μ ν₂ →
      0 < t → t < 1 →
      ν = ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂ →
      ν₁ = ν ∧ ν₂ = ν

/-- Equivalence characterizing $\mu$-ergodic stationary probability measures in
$\mathcal{P}_\mu(X) = \{\nu \in \mathcal{P}(X) : \mu * \nu = \nu\}$. -/
theorem isErgodicStationaryMeasure_iff {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
    [SMul G X] {μ : Measure G} {ν : Measure X} :
    IsErgodicStationaryMeasure μ ν ↔
      IsProbabilityMeasure ν ∧ ProbabilityTheory.IsActionStationary μ ν ∧
        ∀ (ν₁ ν₂ : Measure X) (t : ℝ),
          IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
          ProbabilityTheory.IsActionStationary μ ν₁ → ProbabilityTheory.IsActionStationary μ ν₂ →
          0 < t → t < 1 →
          ν = ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂ →
          ν₁ = ν ∧ ν₂ = ν :=
  Iff.rfl

/-- An ergodic stationary measure is a probability measure. -/
theorem IsErgodicStationaryMeasure.isProbabilityMeasure {G X : Type*} [MeasurableSpace G]
    [MeasurableSpace X] [SMul G X] {μ : Measure G} {ν : Measure X}
    (h : IsErgodicStationaryMeasure μ ν) : IsProbabilityMeasure ν :=
  h.1

/-- An ergodic stationary measure is $\mu$-stationary. -/
theorem IsErgodicStationaryMeasure.isActionStationary {G X : Type*} [MeasurableSpace G]
    [MeasurableSpace X] [SMul G X] {μ : Measure G} {ν : Measure X}
    (h : IsErgodicStationaryMeasure μ ν) : ProbabilityTheory.IsActionStationary μ ν :=
  h.2.1

/-- Empirical Cesàro random-walk occupation measure
$\frac{1}{N} \sum_{k=0}^{N-1} \delta_{g_{k-1}\cdots g_0 \cdot x}$ at horizon $N \ge 1$
(and the zero measure at $N = 0$ by the extended-real convention $0^{-1} \cdot 0 = 0$). -/
noncomputable def empiricalWalkMeasure {G X : Type*} [Monoid G] [MeasurableSpace X]
    [MulAction G X] (w : ℕ → G) (x : X) (N : ℕ) : Measure X :=
  (N : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range N, Measure.dirac (ProbabilityTheory.prefixProd w k • x)

/-- Evaluation of `empiricalWalkMeasure w x N` on a measurable set $s \subseteq X$. -/
theorem empiricalWalkMeasure_apply {G X : Type*} [Monoid G] [MeasurableSpace X]
    [MulAction G X] (w : ℕ → G) (x : X) (N : ℕ) {s : Set X} (hs : MeasurableSet s) :
    empiricalWalkMeasure w x N s =
      (N : ℝ≥0∞)⁻¹ *
        ∑ k ∈ Finset.range N, s.indicator 1 (ProbabilityTheory.prefixProd w k • x) := by
  rw [empiricalWalkMeasure, smul_apply, smul_eq_mul]
  congr 1
  have hsum_eval : ∀ t : Finset ℕ,
      (∑ k ∈ t, Measure.dirac (ProbabilityTheory.prefixProd w k • x)) s =
        ∑ k ∈ t, s.indicator 1 (ProbabilityTheory.prefixProd w k • x) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat, FunLike.coe_add, Pi.add_apply, ih,
        Measure.dirac_apply' _ hs]
  exact hsum_eval (Finset.range N)

/-- For every horizon $N \ge 1$, `empiricalWalkMeasure w x N` is a probability measure on $X$. -/
theorem isProbabilityMeasure_empiricalWalkMeasure {G X : Type*} [Monoid G] [MeasurableSpace X]
    [MulAction G X] (w : ℕ → G) (x : X) {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (empiricalWalkMeasure w x N) := by
  refine ⟨?_⟩
  rw [empiricalWalkMeasure_apply w x N MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N)

/-- Canonical bundled carrier for a stationary random walk on a $G$-space $X$. -/
@[ext]
structure StationaryRandomWalk (G : Type*) (X : Type*) [Group G]
    [MeasurableSpace G] [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X] where
  /-- Step probability measure $\mu$ on $G$. -/
  stepMeasure : Measure G
  /-- Stationary probability measure $\nu$ on $X$. -/
  stationaryMeasure : Measure X
  /-- Step law is a probability measure. -/
  isProb_step : IsProbabilityMeasure stepMeasure
  /-- Target measure is a probability measure. -/
  isProb_stationary : IsProbabilityMeasure stationaryMeasure
  /-- Convolution stationarity $\mu * \nu = \nu$. -/
  stationary : ProbabilityTheory.IsActionStationary stepMeasure stationaryMeasure

example :
    let _ : MeasurableSpace (Equiv.Perm (Fin 2)) := ⊤
    let _ : DiscreteMeasurableSpace (Equiv.Perm (Fin 2)) := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSMul₂ (Equiv.Perm (Fin 2)) (Fin 2) := ⟨.of_discrete⟩
    ∃ w : StationaryRandomWalk (Equiv.Perm (Fin 2)) (Fin 2),
      w.stepMeasure ≠ Measure.dirac 1 ∧ w.stationaryMeasure ≠ Measure.dirac 0 := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 2)) := ⊤
  let _ : DiscreteMeasurableSpace (Equiv.Perm (Fin 2)) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSMul₂ (Equiv.Perm (Fin 2)) (Fin 2) := ⟨.of_discrete⟩
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let μ : Measure (Equiv.Perm (Fin 2)) := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac σ)
  let ν : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have hstat : ProbabilityTheory.IsActionStationary μ ν := by
    rw [ProbabilityTheory.isActionStationary_iff]
    ext s hs
    rw [actionConv_apply μ ν hs]
    have hinv_one : ν ((fun x : Fin 2 ↦ (1 : Equiv.Perm (Fin 2)) • x) ⁻¹' s) = ν s := by
      have hpre : (fun x : Fin 2 ↦ (1 : Equiv.Perm (Fin 2)) • x) ⁻¹' s = s := by ext x; simp
      rw [hpre]
    have hinv_swap : ν ((fun x : Fin 2 ↦ σ • x) ⁻¹' s) = ν s := by
      simp only [ν, smul_apply, FunLike.coe_add, Pi.add_apply, smul_eq_mul,
        Measure.dirac_apply' _ (hs.preimage (measurable_const_smul σ)),
        Measure.dirac_apply' _ hs]
      by_cases hmem0 : (0 : Fin 2) ∈ s <;> by_cases hmem1 : (1 : Fin 2) ∈ s <;>
        simp [σ, Equiv.Perm.smul_def, hmem0, hmem1]
    have hmeas_fun : Measurable (fun g : Equiv.Perm (Fin 2) ↦ ν ((g • ·) ⁻¹' s)) :=
      .of_discrete
    simp only [μ, lintegral_smul_measure, lintegral_add_measure,
      lintegral_dirac' _ hmeas_fun, smul_eq_mul]
    rw [show ν ((fun x : Fin 2 ↦ (1 : Equiv.Perm (Fin 2)) • x) ⁻¹' s) = ν s from hinv_one,
      show ν ((fun x : Fin 2 ↦ σ • x) ⁻¹' s) = ν s from hinv_swap,
      ← two_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  refine ⟨⟨μ, ν, hμ_prob, hν_prob, hstat⟩, ?_, ?_⟩
  · intro hEq
    have hval := congrArg (· {σ}) hEq
    have hσ1 : σ ≠ 1 := by
      intro h
      have := congrArg (fun f : Equiv.Perm (Fin 2) ↦ f 0) h
      simp [σ] at this
    simp [μ, Measure.dirac_apply' _ (measurableSet_singleton σ), hσ1] at hval
  · intro hEq
    have hval := congrArg (· {1}) hEq
    simp [ν, Measure.dirac_apply' _ (measurableSet_singleton (1 : Fin 2))] at hval

end PaperLib.Dynamics.BenoistQuint

