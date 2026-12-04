module

public import PaperLib.Analysis.ParabolicDirichlet.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Compact Domain Exhaustions, Cutoff Drifts, and Forward-Path Positivity Chaining

Self-contained geometric and analytic building blocks under standard Lean axioms for constructing
Dirichlet fundamental solutions of `∂_t + (1 / 2) Δ_x + ⟨b(t, x), ∇_x⟩` on bounded open space-time
domains `Q ⊆ ℝ × E` and propagating local short-time positivity along arbitrary continuous
forward-in-time paths:

1. **Compact space-time domain exhaustion (`domainExhaustion`)**:
   Every bounded open space-time domain `Q ⊆ ℝ × E` (`[Nonempty E]`) has nonempty complement
   (`IsBoundedOpenSpaceTime.compl_nonempty`) and admits the canonical monotone dyadic interior
   exhaustion `domainExhaustion Q k = {q ∈ Q | 2 ^ (-k) < Metric.infDist q Qᶜ}` consisting of
   bounded open subsets (`isBoundedOpenSpaceTime_domainExhaustion`) with compact closures
   (`isCompact_closure_domainExhaustion`), strict compact nesting
   `closure (domainExhaustion Q k) ⊆ domainExhaustion Q (k + 1)`
   (`closure_domainExhaustion_subset`), and full union `⋃ k, domainExhaustion Q k = Q`
   (`iUnion_domainExhaustion`).
2. **Global localized parabolic drifts and Lipschitz killing profiles
   (`localizedDrift`, `killingProfile`, `exists_localized_drift_and_killing_pot`)**:
   Given `IsParabolicDriftOn Q α M L b`, distance-cutoff localization produces for each `k : ℕ` a
   globally defined drift `localizedDrift Q b k` bounded everywhere by the *same* `M`
   (`norm_localizedDrift_le`), globally `L_k`-Lipschitz in space and `L_k`-Hölder of exponent `α`
   in time (`IsParabolicDriftOn Set.univ α M L_k`), agreeing with `b` on
   `domainExhaustion Q (2 * k + 2)` (`localizedDrift_eq_of_mem_domainExhaustion`), paired with a
   `[0, 1]`-valued `1`-Lipschitz / `1`-Hölder killing potential profile `killingProfile Q k`
   vanishing precisely on `closure (domainExhaustion Q (2 * k + 1))`
   (`mem_closure_domainExhaustion_iff_killingProfile_eq_zero`) and uniformly bounded below by a
   positive constant `c_k > 0` outside `domainExhaustion Q (2 * k + 2)`
   (`exists_pos_le_killingProfile_of_notMem`).
3. **Piecewise-affine Lipschitz forward-path regularization and Chapman–Kolmogorov positivity
   chaining (`exists_lipschitzOnWith_forwardPathIn`, `pos_of_hasForwardPathIn_of_local_pos`,
   `pos_of_hasForwardPathIn_of_cylinder_lower_bound`)**:
   Every continuous forward-in-time path in an open set `Q` admits a Lipschitz approximation with
   fixed endpoints whose uniform `(η, 3η)` closed cylinders remain inside `Q`, allowing short-time
   interior cylinder positivity to chain across `N` steps via the Chapman–Kolmogorov identity.

## Main declarations

* `TauCeti.PDE.IsBoundedOpenSpaceTime.compl_nonempty`.
* `TauCeti.PDE.domainExhaustion`, `TauCeti.PDE.domainExhaustion_def`,
  `TauCeti.PDE.mem_domainExhaustion`, `TauCeti.PDE.domainExhaustion_empty`,
  `TauCeti.PDE.domainExhaustion_subset`, `TauCeti.PDE.domainExhaustion_mono`,
  `TauCeti.PDE.isBoundedOpenSpaceTime_domainExhaustion`,
  `TauCeti.PDE.closure_domainExhaustion_subset`,
  `TauCeti.PDE.isCompact_closure_domainExhaustion`,
  `TauCeti.PDE.iUnion_domainExhaustion`.
* `TauCeti.PDE.domainCutoff`, `TauCeti.PDE.domainCutoff_def`,
  `TauCeti.PDE.localizedDrift`, `TauCeti.PDE.localizedDrift_def`,
  `TauCeti.PDE.localizedDrift_zero`, `TauCeti.PDE.localizedDrift_eq_zero_of_notMem`,
  `TauCeti.PDE.localizedDrift_eq_of_mem_domainExhaustion`,
  `TauCeti.PDE.norm_localizedDrift_le`.
* `TauCeti.PDE.killingProfile`, `TauCeti.PDE.killingProfile_def`,
  `TauCeti.PDE.killingProfile_bounds`,
  `TauCeti.PDE.abs_killingProfile_sub_le_space`,
  `TauCeti.PDE.abs_killingProfile_sub_le_time`,
  `TauCeti.PDE.mem_closure_domainExhaustion_iff_killingProfile_eq_zero`,
  `TauCeti.PDE.exists_pos_le_killingProfile_of_notMem`,
  `TauCeti.PDE.exists_localized_drift_and_killing_pot`.
* `TauCeti.PDE.exists_lipschitzOnWith_forwardPathIn`,
  `TauCeti.PDE.pos_of_hasForwardPathIn_of_local_pos`,
  `TauCeti.PDE.pos_of_hasForwardPathIn_of_cylinder_lower_bound`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped BigOperators NNReal

namespace TauCeti.PDE

/-! ### 1. Compact Exhaustion of Bounded Open Space-Time Domains -/

section DomainExhaustion

/-- Every bounded open space-time domain `Q ⊆ ℝ × E` (with `Nonempty E`) has nonempty complement,
since the time axis `ℝ` is metrically unbounded. -/
theorem IsBoundedOpenSpaceTime.compl_nonempty {E : Type*} [PseudoMetricSpace E] [Nonempty E]
    {Q : Set (ℝ × E)} (hQ : IsBoundedOpenSpaceTime Q) : Qᶜ.Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  obtain ⟨R, hR⟩ := hQ.isBounded.subset_closedBall ((0 : ℝ), x₀)
  refine ⟨(max R 0 + 1, x₀), fun hmem ↦ ?_⟩
  have hdist := Metric.mem_closedBall.mp (hR hmem)
  rw [Prod.dist_eq, max_le_iff] at hdist
  have ht : max R 0 + 1 ≤ R := by
    have hpos : 0 ≤ max R 0 + 1 := by
      have h0 : (0 : ℝ) ≤ max R 0 := le_max_right R 0
      linarith
    have hd : dist (max R 0 + 1) (0 : ℝ) = max R 0 + 1 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos]
    linarith [hdist.1]
  linarith [le_max_left R 0]

/-- Dyadic interior exhaustion `{q ∈ Q | 2 ^ (-k) < Metric.infDist q Qᶜ}` of a space-time set
`Q ⊆ ℝ × E`. -/
def domainExhaustion {E : Type*} [PseudoMetricSpace E] (Q : Set (ℝ × E)) (k : ℕ) :
    Set (ℝ × E) :=
  {q ∈ Q | (2 : ℝ) ^ (-(k : ℤ)) < Metric.infDist q Qᶜ}

/-- Definitional unfolding of `domainExhaustion`. -/
theorem domainExhaustion_def {E : Type*} [PseudoMetricSpace E] (Q : Set (ℝ × E)) (k : ℕ) :
    domainExhaustion Q k = {q ∈ Q | (2 : ℝ) ^ (-(k : ℤ)) < Metric.infDist q Qᶜ} := rfl

/-- Membership characterization for `domainExhaustion Q k`. -/
@[simp]
theorem mem_domainExhaustion {E : Type*} [PseudoMetricSpace E] {Q : Set (ℝ × E)} {k : ℕ}
    {q : ℝ × E} :
    q ∈ domainExhaustion Q k ↔ q ∈ Q ∧ (2 : ℝ) ^ (-(k : ℤ)) < Metric.infDist q Qᶜ := Iff.rfl

/-- Exhaustion of the empty domain is empty at every stage `k`. -/
@[simp]
theorem domainExhaustion_empty {E : Type*} [PseudoMetricSpace E] (k : ℕ) :
    domainExhaustion (∅ : Set (ℝ × E)) k = ∅ := by
  ext q
  simp

/-- Every exhaustion stage `domainExhaustion Q k` is contained in `Q`. -/
theorem domainExhaustion_subset {E : Type*} [PseudoMetricSpace E] (Q : Set (ℝ × E)) (k : ℕ) :
    domainExhaustion Q k ⊆ Q :=
  fun _ hq ↦ hq.1

/-- Monotonicity of `domainExhaustion Q k` in the stage index `k`. -/
theorem domainExhaustion_mono {E : Type*} [PseudoMetricSpace E] (Q : Set (ℝ × E))
    {k m : ℕ} (hkm : k ≤ m) :
    domainExhaustion Q k ⊆ domainExhaustion Q m := by
  intro q hq
  refine ⟨hq.1, lt_of_le_of_lt ?_ hq.2⟩
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

/-- Every stage `domainExhaustion Q k` of a bounded open space-time domain `Q` is bounded and
open. -/
theorem isBoundedOpenSpaceTime_domainExhaustion {E : Type*} [PseudoMetricSpace E]
    {Q : Set (ℝ × E)} (hQ : IsBoundedOpenSpaceTime Q) (k : ℕ) :
    IsBoundedOpenSpaceTime (domainExhaustion Q k) := by
  rw [isBoundedOpenSpaceTime_iff]
  refine ⟨?_, hQ.isBounded.subset (domainExhaustion_subset Q k)⟩
  have hopen_dist : IsOpen {q : ℝ × E | (2 : ℝ) ^ (-(k : ℤ)) < Metric.infDist q Qᶜ} :=
    isOpen_lt continuous_const (Metric.continuous_infDist_pt Qᶜ)
  exact hQ.isOpen.inter hopen_dist

/-- Strict compact-exhaustion nesting `closure (domainExhaustion Q k) ⊆ domainExhaustion Q (k + 1)`
for every `k : ℕ`. -/
theorem closure_domainExhaustion_subset {E : Type*} [PseudoMetricSpace E]
    (Q : Set (ℝ × E)) (k : ℕ) :
    closure (domainExhaustion Q k) ⊆ domainExhaustion Q (k + 1) := by
  have hclosed : IsClosed {q : ℝ × E | (2 : ℝ) ^ (-(k : ℤ)) ≤ Metric.infDist q Qᶜ} :=
    isClosed_le continuous_const (Metric.continuous_infDist_pt Qᶜ)
  have hsub : domainExhaustion Q k ⊆
      {q : ℝ × E | (2 : ℝ) ^ (-(k : ℤ)) ≤ Metric.infDist q Qᶜ} :=
    fun _ hq ↦ hq.2.le
  have hcl := closure_minimal hsub hclosed
  intro q hq
  have hle : (2 : ℝ) ^ (-(k : ℤ)) ≤ Metric.infDist q Qᶜ := hcl hq
  have hpow_lt : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(k : ℤ)) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  have hqQ : q ∈ Q := by
    by_contra hnot
    have hzero : Metric.infDist q Qᶜ = 0 := Metric.infDist_zero_of_mem hnot
    linarith
  exact ⟨hqQ, hpow_lt.trans_le hle⟩

/-- In a proper metric space `E` (in particular `EuclideanSpace ℝ ι`), the closure of every stage
`domainExhaustion Q k` of a bounded open space-time domain is compact. -/
theorem isCompact_closure_domainExhaustion {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {Q : Set (ℝ × E)} (hQ : IsBoundedOpenSpaceTime Q) (k : ℕ) :
    IsCompact (closure (domainExhaustion Q k)) :=
  (hQ.isBounded.subset (domainExhaustion_subset Q k)).isCompact_closure

/-- Full exhaustion property `(⋃ k : ℕ, domainExhaustion Q k) = Q` for any bounded open space-time
domain `Q` when `Nonempty E`. -/
theorem iUnion_domainExhaustion {E : Type*} [PseudoMetricSpace E] [Nonempty E]
    {Q : Set (ℝ × E)} (hQ : IsBoundedOpenSpaceTime Q) :
    (⋃ k : ℕ, domainExhaustion Q k) = Q := by
  have hQc : Qᶜ.Nonempty := hQ.compl_nonempty
  refine Subset.antisymm (iUnion_subset (domainExhaustion_subset Q)) ?_
  intro q hq
  have hnot_compl : q ∉ Qᶜ := notMem_compl_iff.mpr hq
  have hd_pos : 0 < Metric.infDist q Qᶜ :=
    (hQ.isOpen.isClosed_compl.notMem_iff_infDist_pos hQc).mp hnot_compl
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hd_pos (by norm_num : ((2 : ℝ)⁻¹) < 1)
  refine mem_iUnion.mpr ⟨k, hq, ?_⟩
  have hzpow : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ)⁻¹) ^ k := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rwa [hzpow]

end DomainExhaustion

/-! ### 2. Localized Global Parabolic Drifts and Lipschitz Killing Profiles -/

section LocalizedDriftAndKilling

private lemma abs_min_sub_min_le (c u v : ℝ) : |min c u - min c v| ≤ |u - v| := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · rcases le_total c v with hcv | hvc
    · have h1 : min c v = c := min_eq_left hcv
      have h2 : min c u ≤ c := min_le_left c u
      linarith [abs_nonneg (u - v)]
    · have h1 : min c v = v := min_eq_right hvc
      have h2 : min c u ≤ u := min_le_right c u
      linarith [le_abs_self (u - v)]
  · rcases le_total c u with hcu | huc
    · have h1 : min c u = c := min_eq_left hcu
      have h2 : min c v ≤ c := min_le_left c v
      linarith [abs_nonneg (u - v)]
    · have h1 : min c u = u := min_eq_right huc
      have h2 : min c v ≤ v := min_le_right c v
      linarith [neg_le_abs (u - v)]

private lemma abs_max_sub_max_le (c u v : ℝ) : |max c u - max c v| ≤ |u - v| := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · rcases le_total u c with huc | hcu
    · have h1 : max c u = c := max_eq_left huc
      have h2 : c ≤ max c v := le_max_left c v
      linarith [abs_nonneg (u - v)]
    · have h1 : max c u = u := max_eq_right hcu
      have h2 : v ≤ max c v := le_max_right c v
      linarith [le_abs_self (u - v)]
  · rcases le_total v c with hvc | hcv
    · have h1 : max c v = c := max_eq_left hvc
      have h2 : c ≤ max c u := le_max_left c u
      linarith [abs_nonneg (u - v)]
    · have h1 : max c v = v := max_eq_right hcv
      have h2 : u ≤ max c u := le_max_right c u
      linarith [neg_le_abs (u - v)]

private lemma abs_clamp_sub_le (h u v : ℝ) :
    |max 0 (min h u) - max 0 (min h v)| ≤ |u - v| :=
  (abs_max_sub_max_le 0 (min h u) (min h v)).trans (abs_min_sub_min_le h u v)

private lemma abs_infDist_sub_le {α : Type*} [PseudoMetricSpace α] (s : Set α) (p q : α) :
    |Metric.infDist p s - Metric.infDist q s| ≤ dist p q := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [Metric.infDist_le_infDist_add_dist (x := p) (y := q) (s := s)]
  · have hqp := Metric.infDist_le_infDist_add_dist (x := q) (y := p) (s := s)
    rw [dist_comm] at hqp
    linarith

private lemma le_rpow_of_le_one {u α : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hα1 : α ≤ 1) : u ≤ u ^ α := by
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · exact Real.rpow_nonneg le_rfl α
  · have hle := Real.rpow_le_rpow_of_exponent_ge hpos hu1 hα1
    rwa [Real.rpow_one] at hle

/-- Dyadic Lipschitz distance cutoff `η_k(q) ∈ [0, 1]` equal to `1` on
`domainExhaustion Q (2 * k + 2)` and vanishing where `Metric.infDist q Qᶜ ≤ 2 ^ (-(2 * k + 3))`. -/
def domainCutoff {E : Type*} [PseudoMetricSpace E] (Q : Set (ℝ × E)) (k : ℕ) (q : ℝ × E) : ℝ :=
  max 0 (min 1
    ((2 : ℝ) ^ (2 * k + 3) * (Metric.infDist q Qᶜ - (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ)))))

/-- Definitional unfolding of `domainCutoff`. -/
theorem domainCutoff_def {E : Type*} [PseudoMetricSpace E] (Q : Set (ℝ × E)) (k : ℕ)
    (q : ℝ × E) :
    domainCutoff Q k q =
      max 0 (min 1
        ((2 : ℝ) ^ (2 * k + 3) *
          (Metric.infDist q Qᶜ - (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ))))) := rfl

private lemma domainCutoff_nonneg {E : Type*} [PseudoMetricSpace E] (Q : Set (ℝ × E)) (k : ℕ)
    (q : ℝ × E) : 0 ≤ domainCutoff Q k q :=
  le_max_left 0 _

private lemma domainCutoff_le_one {E : Type*} [PseudoMetricSpace E] (Q : Set (ℝ × E)) (k : ℕ)
    (q : ℝ × E) : domainCutoff Q k q ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma domainCutoff_eq_zero_of_infDist_le {E : Type*} [PseudoMetricSpace E]
    (Q : Set (ℝ × E)) (k : ℕ) {q : ℝ × E}
    (hle : Metric.infDist q Qᶜ ≤ (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ))) :
    domainCutoff Q k q = 0 := by
  rw [domainCutoff_def]
  have hsub : Metric.infDist q Qᶜ - (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ)) ≤ 0 :=
    sub_nonpos.mpr hle
  have hmul : (2 : ℝ) ^ (2 * k + 3) *
      (Metric.infDist q Qᶜ - (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub
  exact max_eq_left ((min_le_right 1 _).trans hmul)

private lemma lt_infDist_of_domainCutoff_ne_zero {E : Type*} [PseudoMetricSpace E]
    {Q : Set (ℝ × E)} {k : ℕ} {q : ℝ × E} (hne : domainCutoff Q k q ≠ 0) :
    (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ)) < Metric.infDist q Qᶜ := by
  by_contra hnot
  exact hne (domainCutoff_eq_zero_of_infDist_le Q k (not_lt.mp hnot))

private lemma mem_of_pos_infDist_compl {E : Type*} [PseudoMetricSpace E] {Q : Set (ℝ × E)}
    {q : ℝ × E} (hpos : 0 < Metric.infDist q Qᶜ) : q ∈ Q := by
  by_contra hnot
  have hzero : Metric.infDist q Qᶜ = 0 := Metric.infDist_zero_of_mem hnot
  linarith

private lemma abs_domainCutoff_sub_le {E : Type*} [PseudoMetricSpace E] (Q : Set (ℝ × E))
    (k : ℕ) (p q : ℝ × E) :
    |domainCutoff Q k p - domainCutoff Q k q| ≤ (2 : ℝ) ^ (2 * k + 3) * dist p q := by
  rw [domainCutoff_def, domainCutoff_def]
  set r : ℝ := (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ))
  set S : ℝ := (2 : ℝ) ^ (2 * k + 3)
  have hS : 0 ≤ S := by positivity
  calc
    |max 0 (min 1 (S * (Metric.infDist p Qᶜ - r))) -
        max 0 (min 1 (S * (Metric.infDist q Qᶜ - r)))|
      ≤ |S * (Metric.infDist p Qᶜ - r) - S * (Metric.infDist q Qᶜ - r)| :=
        abs_clamp_sub_le 1 _ _
    _ = S * |Metric.infDist p Qᶜ - Metric.infDist q Qᶜ| := by
        rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg hS]
    _ ≤ S * dist p q :=
        mul_le_mul_of_nonneg_left (abs_infDist_sub_le Qᶜ p q) hS

/-- Globally defined localized drift `η_k(t, x) • b(t, x)` agreeing with `b` on
`domainExhaustion Q (2 * k + 2)` and vanishing where `Metric.infDist (t, x) Qᶜ ≤ 2 ^ (-(2 * k + 3))`
(in particular outside `Q`). -/
def localizedDrift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set (ℝ × E)) (b : ℝ → E → E) (k : ℕ) (t : ℝ) (x : E) : E :=
  domainCutoff Q k (t, x) • b t x

/-- Definitional unfolding of `localizedDrift`. -/
theorem localizedDrift_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set (ℝ × E)) (b : ℝ → E → E) (k : ℕ) (t : ℝ) (x : E) :
    localizedDrift Q b k t x = domainCutoff Q k (t, x) • b t x := rfl

/-- Localization of the zero drift is identically zero. -/
@[simp]
theorem localizedDrift_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set (ℝ × E)) (k : ℕ) (t : ℝ) (x : E) :
    localizedDrift Q (0 : ℝ → E → E) k t x = 0 := by
  simp [localizedDrift_def]

/-- `localizedDrift Q b k` vanishes outside `Q`. -/
theorem localizedDrift_eq_zero_of_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set (ℝ × E)} (b : ℝ → E → E) (k : ℕ) {t : ℝ} {x : E} (hnot : (t, x) ∉ Q) :
    localizedDrift Q b k t x = 0 := by
  rw [localizedDrift_def]
  have hzero : Metric.infDist (t, x) Qᶜ = 0 := Metric.infDist_zero_of_mem hnot
  have hle : Metric.infDist (t, x) Qᶜ ≤ (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ)) := by
    rw [hzero]
    positivity
  rw [domainCutoff_eq_zero_of_infDist_le Q k hle, zero_smul]

/-- `localizedDrift Q b k` agrees with `b` on `domainExhaustion Q (2 * k + 2)`. -/
theorem localizedDrift_eq_of_mem_domainExhaustion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Q : Set (ℝ × E)} (b : ℝ → E → E) (k : ℕ) {t : ℝ} {x : E}
    (hmem : (t, x) ∈ domainExhaustion Q (2 * k + 2)) :
    localizedDrift Q b k t x = b t x := by
  rw [localizedDrift_def, domainCutoff_def]
  have hd : (2 : ℝ) ^ (-((2 * k + 2 : ℕ) : ℤ)) < Metric.infDist (t, x) Qᶜ := hmem.2
  have hpow2 : (2 : ℝ) ^ (-((2 * k + 2 : ℕ) : ℤ)) =
      2 * (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have hsucc : (2 : ℝ) ^ (2 * k + 3) = 2 * (2 : ℝ) ^ (2 * k + 2) := by ring
    rw [hsucc, mul_inv_rev]
    ring
  have hprod : (2 : ℝ) ^ (2 * k + 3) * (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast]
    exact mul_inv_cancel₀ (by positivity)
  have hdiff : (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ)) <
      Metric.infDist (t, x) Qᶜ - (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ)) := by
    linarith
  have hge_one : 1 ≤ (2 : ℝ) ^ (2 * k + 3) *
      (Metric.infDist (t, x) Qᶜ - (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ))) := by
    have hlt := mul_lt_mul_of_pos_left hdiff (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * k + 3))
    linarith
  rw [min_eq_left hge_one, max_eq_right zero_le_one, one_smul]

/-- Uniform global norm bound `‖localizedDrift Q b k t x‖ ≤ M` with the *same* `M` independent of
`k`. -/
theorem norm_localizedDrift_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set (ℝ × E)} {α M L : ℝ} {b : ℝ → E → E} (hb : IsParabolicDriftOn Q α M L b)
    (k : ℕ) (t : ℝ) (x : E) :
    ‖localizedDrift Q b k t x‖ ≤ M := by
  have hM : 0 ≤ M := (isParabolicDriftOn_iff.mp hb).2.2.1
  have hb_norm := (isParabolicDriftOn_iff.mp hb).2.2.2.2.1
  by_cases hmem : (t, x) ∈ Q
  · rw [localizedDrift_def, norm_smul, Real.norm_of_nonneg (domainCutoff_nonneg Q k (t, x))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (domainCutoff_le_one Q k (t, x))).trans
      (hb_norm hmem)
  · rw [localizedDrift_eq_zero_of_notMem b k hmem, norm_zero]
    exact hM

/-- `[0, 1]`-valued Lipschitz killing potential profile vanishing on
`closure (domainExhaustion Q (2 * k + 1))` and strictly positive outside it. -/
def killingProfile {E : Type*} [PseudoMetricSpace E] (Q : Set (ℝ × E)) (k : ℕ)
    (t : ℝ) (x : E) : ℝ :=
  @ite ℝ (domainExhaustion Q (2 * k + 1)).Nonempty (Classical.propDecidable _)
    (min 1 (Metric.infDist (t, x) (domainExhaustion Q (2 * k + 1)))) 1

/-- Definitional unfolding of `killingProfile`. -/
theorem killingProfile_def {E : Type*} [PseudoMetricSpace E] (Q : Set (ℝ × E)) (k : ℕ)
    (t : ℝ) (x : E) :
    killingProfile Q k t x =
      @ite ℝ (domainExhaustion Q (2 * k + 1)).Nonempty (Classical.propDecidable _)
        (min 1 (Metric.infDist (t, x) (domainExhaustion Q (2 * k + 1)))) 1 := rfl

/-- Pointwise `[0, 1]` bounds on `killingProfile Q k`. -/
theorem killingProfile_bounds {E : Type*} [PseudoMetricSpace E] (Q : Set (ℝ × E)) (k : ℕ)
    (t : ℝ) (x : E) :
    0 ≤ killingProfile Q k t x ∧ killingProfile Q k t x ≤ 1 := by
  classical
  rw [killingProfile_def]
  split_ifs with hne
  · exact ⟨le_min zero_le_one Metric.infDist_nonneg, min_le_left 1 _⟩
  · exact ⟨zero_le_one, le_rfl⟩

private lemma abs_killingProfile_sub_le_dist {E : Type*} [PseudoMetricSpace E]
    (Q : Set (ℝ × E)) (k : ℕ) (t s : ℝ) (x y : E) :
    |killingProfile Q k t x - killingProfile Q k s y| ≤ dist (t, x) (s, y) := by
  classical
  rw [killingProfile_def, killingProfile_def]
  split_ifs with hne
  · exact (abs_min_sub_min_le 1 _ _).trans
      (abs_infDist_sub_le (domainExhaustion Q (2 * k + 1)) (t, x) (s, y))
  · simp [dist_nonneg]

/-- Spatial `1`-Lipschitz continuity of `killingProfile Q k`. -/
theorem abs_killingProfile_sub_le_space {E : Type*} [NormedAddCommGroup E]
    (Q : Set (ℝ × E)) (k : ℕ) (t : ℝ) (x y : E) :
    |killingProfile Q k t x - killingProfile Q k t y| ≤ 1 * ‖x - y‖ := by
  have hd : dist (t, x) (t, y) = ‖x - y‖ := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
  rw [one_mul, ← hd]
  exact abs_killingProfile_sub_le_dist Q k t t x y

/-- Temporal `1`-Hölder continuity of exponent `α ∈ (0, 1]` for `killingProfile Q k`. -/
theorem abs_killingProfile_sub_le_time {E : Type*} [PseudoMetricSpace E]
    (Q : Set (ℝ × E)) (k : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (t s : ℝ) (x : E) :
    |killingProfile Q k t x - killingProfile Q k s x| ≤ 1 * |t - s| ^ α := by
  rw [one_mul]
  rcases le_or_gt |t - s| 1 with hle1 | hgt1
  · have hd : dist (t, x) (s, x) = |t - s| := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
    calc
      |killingProfile Q k t x - killingProfile Q k s x|
        ≤ dist (t, x) (s, x) := abs_killingProfile_sub_le_dist Q k t s x x
      _ = |t - s| := hd
      _ ≤ |t - s| ^ α := le_rpow_of_le_one (abs_nonneg _) hle1 hα1
  · have hb1 := killingProfile_bounds Q k t x
    have hb2 := killingProfile_bounds Q k s x
    have habs_le_one : |killingProfile Q k t x - killingProfile Q k s x| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    exact habs_le_one.trans (Real.one_le_rpow hgt1.le hα0.le)

/-- Zero-locus characterization of `killingProfile Q k`: it vanishes precisely on
`closure (domainExhaustion Q (2 * k + 1))`. -/
theorem mem_closure_domainExhaustion_iff_killingProfile_eq_zero {E : Type*} [PseudoMetricSpace E]
    (Q : Set (ℝ × E)) (k : ℕ) (t : ℝ) (x : E) :
    (t, x) ∈ closure (domainExhaustion Q (2 * k + 1)) ↔ killingProfile Q k t x = 0 := by
  classical
  rw [killingProfile_def]
  split_ifs with hne
  · rw [Metric.mem_closure_iff_infDist_zero hne]
    refine ⟨fun h0 ↦ by simp [h0], fun hmin ↦ ?_⟩
    rcases min_eq_iff.mp hmin with ⟨h10, _⟩ | ⟨hd0, _⟩
    · norm_num at h10
    · exact hd0
  · have hemp : domainExhaustion Q (2 * k + 1) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [hemp]

/-- Uniform positive lower bound `c_k ≤ killingProfile Q k t x` outside
`domainExhaustion Q (2 * k + 2)`. -/
theorem exists_pos_le_killingProfile_of_notMem {E : Type*} [PseudoMetricSpace E]
    (Q : Set (ℝ × E)) (k : ℕ) :
    ∃ c_k : ℝ, 0 < c_k ∧
      ∀ t x, (t, x) ∉ domainExhaustion Q (2 * k + 2) → c_k ≤ killingProfile Q k t x := by
  classical
  set c_k : ℝ := ((2 : ℝ) ^ (2 * k + 2))⁻¹
  have hc_pos : 0 < c_k := by positivity
  have hc_le_one : c_k ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨c_k, hc_pos, fun t x hnot ↦ ?_⟩
  rw [killingProfile_def]
  split_ifs with hne
  · refine le_min hc_le_one ((Metric.le_infDist hne).mpr fun p hp ↦ ?_)
    have hq_le : Metric.infDist (t, x) Qᶜ ≤ c_k := by
      by_cases hqQ : (t, x) ∈ Q
      · have hnot_lt : ¬ (2 : ℝ) ^ (-((2 * k + 2 : ℕ) : ℤ)) < Metric.infDist (t, x) Qᶜ :=
          fun hlt ↦ hnot ⟨hqQ, hlt⟩
        have hzpow : (2 : ℝ) ^ (-((2 * k + 2 : ℕ) : ℤ)) = c_k := by
          rw [zpow_neg, zpow_natCast]
        linarith [not_lt.mp hnot_lt]
      · rw [Metric.infDist_zero_of_mem hqQ]
        exact hc_pos.le
    have hp_gt : 2 * c_k < Metric.infDist p Qᶜ := by
      have hzpow : (2 : ℝ) ^ (-((2 * k + 1 : ℕ) : ℤ)) = 2 * c_k := by
        simp only [c_k, zpow_neg, zpow_natCast]
        have hsucc : (2 : ℝ) ^ (2 * k + 2) = 2 * (2 : ℝ) ^ (2 * k + 1) := by ring
        rw [hsucc, mul_inv_rev]
        ring
      linarith [hp.2]
    have htri := Metric.infDist_le_infDist_add_dist (x := p) (y := (t, x)) (s := Qᶜ)
    rw [dist_comm] at htri
    linarith
  · exact hc_le_one

private lemma both_mem_of_dist_lt_of_cutoff_ne_zero {E : Type*} [PseudoMetricSpace E]
    {Q : Set (ℝ × E)} {k : ℕ} {p q : ℝ × E}
    (hdist : dist p q < ((2 : ℝ) ^ (2 * k + 4))⁻¹)
    (hor : domainCutoff Q k p ≠ 0 ∨ domainCutoff Q k q ≠ 0) :
    p ∈ Q ∧ q ∈ Q := by
  set r : ℝ := ((2 : ℝ) ^ (2 * k + 3))⁻¹
  have hr_pos : 0 < r := by positivity
  have hr_eq : (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ)) = r := by
    rw [zpow_neg, zpow_natCast]
  have hhalf : ((2 : ℝ) ^ (2 * k + 4))⁻¹ = r / 2 := by
    simp only [r]
    have hsucc : (2 : ℝ) ^ (2 * k + 4) = 2 * (2 : ℝ) ^ (2 * k + 3) := by ring
    rw [hsucc, mul_inv_rev]
    ring
  rw [hhalf] at hdist
  rcases hor with hp_ne | hq_ne
  · have hp_gt : r < Metric.infDist p Qᶜ :=
      hr_eq ▸ lt_infDist_of_domainCutoff_ne_zero hp_ne
    have htri := Metric.infDist_le_infDist_add_dist (x := p) (y := q) (s := Qᶜ)
    have hq_pos : 0 < Metric.infDist q Qᶜ := by linarith
    exact ⟨mem_of_pos_infDist_compl (hr_pos.trans hp_gt), mem_of_pos_infDist_compl hq_pos⟩
  · have hq_gt : r < Metric.infDist q Qᶜ :=
      hr_eq ▸ lt_infDist_of_domainCutoff_ne_zero hq_ne
    have htri := Metric.infDist_le_infDist_add_dist (x := q) (y := p) (s := Qᶜ)
    rw [dist_comm] at htri
    have hp_pos : 0 < Metric.infDist p Qᶜ := by linarith
    exact ⟨mem_of_pos_infDist_compl hp_pos, mem_of_pos_infDist_compl (hr_pos.trans hq_gt)⟩

/-- **Existence of global localized parabolic drift and Lipschitz killing potential**:
for every `IsParabolicDriftOn Q α M L b` and stage `k : ℕ`, `localizedDrift Q b k` is globally
bounded by `M`, globally `L_k`-Lipschitz in space and `L_k`-Hölder of exponent `α` in time, and
equal to `b` on `domainExhaustion Q (2 * k + 2)`, while `killingProfile Q k` satisfies all `[0, 1]`,
Lipschitz/Hölder, zero-set, and exterior positivity properties. -/
theorem exists_localized_drift_and_killing_pot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Q : Set (ℝ × E)} {α M L : ℝ} {b : ℝ → E → E}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ) :
    ∃ L_k : ℝ, 0 ≤ L_k ∧
      IsParabolicDriftOn Set.univ α M L_k (localizedDrift Q b k) ∧
      (∀ t x, ‖localizedDrift Q b k t x‖ ≤ M) ∧
      (∀ t x y, ‖localizedDrift Q b k t x - localizedDrift Q b k t y‖ ≤ L_k * ‖x - y‖) ∧
      (∀ t s x, ‖localizedDrift Q b k t x - localizedDrift Q b k s x‖ ≤ L_k * |t - s| ^ α) ∧
      (∀ t x, (t, x) ∈ domainExhaustion Q (2 * k + 2) →
        localizedDrift Q b k t x = b t x) ∧
      (∀ t x, 0 ≤ killingProfile Q k t x ∧ killingProfile Q k t x ≤ 1) ∧
      (∀ t x y, |killingProfile Q k t x - killingProfile Q k t y| ≤ 1 * ‖x - y‖) ∧
      (∀ t s x, |killingProfile Q k t x - killingProfile Q k s x| ≤ 1 * |t - s| ^ α) ∧
      (∀ t x, (t, x) ∈ closure (domainExhaustion Q (2 * k + 1)) ↔
        killingProfile Q k t x = 0) ∧
      (∃ c_k : ℝ, 0 < c_k ∧
        ∀ t x, (t, x) ∉ domainExhaustion Q (2 * k + 2) → c_k ≤ killingProfile Q k t x) := by
  obtain ⟨hα0, hα1, hM, hL, hb_norm, hb_space, hb_time⟩ := isParabolicDriftOn_iff.mp hb
  set S : ℝ := (2 : ℝ) ^ (2 * k + 3)
  set δ : ℝ := ((2 : ℝ) ^ (2 * k + 4))⁻¹
  have hS_pos : 0 < S := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hδα_pos : 0 < δ ^ α := Real.rpow_pos_of_pos hδ_pos α
  set L_k : ℝ := max (S * M + L) (max (2 * M / δ) (2 * M / δ ^ α))
  have hLk_nonneg : 0 ≤ L_k := by
    refine le_trans ?_ (le_max_left _ _)
    positivity
  have hLk_left : S * M + L ≤ L_k := le_max_left _ _
  have hLk_mid : 2 * M / δ ≤ L_k := (le_max_left _ _).trans (le_max_right _ _)
  have hLk_right : 2 * M / δ ^ α ≤ L_k := (le_max_right _ _).trans (le_max_right _ _)
  have hspace : ∀ t x y,
      ‖localizedDrift Q b k t x - localizedDrift Q b k t y‖ ≤ L_k * ‖x - y‖ := by
    intro t x y
    rcases le_or_gt δ ‖x - y‖ with hbig | hsmall
    · have h2M : ‖localizedDrift Q b k t x - localizedDrift Q b k t y‖ ≤ 2 * M := by
        calc
          ‖localizedDrift Q b k t x - localizedDrift Q b k t y‖
            ≤ ‖localizedDrift Q b k t x‖ + ‖localizedDrift Q b k t y‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (norm_localizedDrift_le hb k t x)
              (norm_localizedDrift_le hb k t y)
          _ = 2 * M := by ring
      have h1 : 2 * M ≤ (2 * M / δ) * ‖x - y‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
        exact mul_le_mul_of_nonneg_left hbig (by positivity)
      exact h2M.trans (h1.trans (mul_le_mul_of_nonneg_right hLk_mid (norm_nonneg _)))
    · by_cases hboth0 : domainCutoff Q k (t, x) = 0 ∧ domainCutoff Q k (t, y) = 0
      · rw [localizedDrift_def, localizedDrift_def, hboth0.1, hboth0.2, zero_smul, zero_smul,
          sub_self, norm_zero]
        exact mul_nonneg hLk_nonneg (norm_nonneg _)
      · have hor : domainCutoff Q k (t, x) ≠ 0 ∨ domainCutoff Q k (t, y) ≠ 0 :=
          not_and_or.mp hboth0
        have hd : dist (t, x) (t, y) = ‖x - y‖ := by
          rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
        have hdist_lt : dist (t, x) (t, y) < δ := by rwa [hd]
        obtain ⟨hxQ, hyQ⟩ := both_mem_of_dist_lt_of_cutoff_ne_zero hdist_lt hor
        have hdecomp : localizedDrift Q b k t x - localizedDrift Q b k t y =
            (domainCutoff Q k (t, x) - domainCutoff Q k (t, y)) • b t x +
              domainCutoff Q k (t, y) • (b t x - b t y) := by
          simp only [localizedDrift_def, sub_smul, smul_sub]
          abel
        have hcut_lip : |domainCutoff Q k (t, x) - domainCutoff Q k (t, y)| ≤ S * ‖x - y‖ := by
          rw [← hd]
          exact abs_domainCutoff_sub_le Q k (t, x) (t, y)
        calc
          ‖localizedDrift Q b k t x - localizedDrift Q b k t y‖
            ≤ ‖(domainCutoff Q k (t, x) - domainCutoff Q k (t, y)) • b t x‖ +
                ‖domainCutoff Q k (t, y) • (b t x - b t y)‖ := by
              rw [hdecomp]
              exact norm_add_le _ _
          _ = |domainCutoff Q k (t, x) - domainCutoff Q k (t, y)| * ‖b t x‖ +
                domainCutoff Q k (t, y) * ‖b t x - b t y‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs,
                Real.norm_of_nonneg (domainCutoff_nonneg Q k (t, y))]
          _ ≤ (S * ‖x - y‖) * M + 1 * (L * ‖x - y‖) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul hcut_lip (hb_norm hxQ) (norm_nonneg _) (by positivity)
              · exact mul_le_mul (domainCutoff_le_one Q k (t, y)) (hb_space hxQ hyQ)
                  (norm_nonneg _) zero_le_one
          _ = (S * M + L) * ‖x - y‖ := by ring
          _ ≤ L_k * ‖x - y‖ := mul_le_mul_of_nonneg_right hLk_left (norm_nonneg _)
  have htime : ∀ t s x,
      ‖localizedDrift Q b k t x - localizedDrift Q b k s x‖ ≤ L_k * |t - s| ^ α := by
    intro t s x
    have hrpow_nonneg : 0 ≤ |t - s| ^ α := Real.rpow_nonneg (abs_nonneg _) α
    rcases le_or_gt δ |t - s| with hbig | hsmall
    · have h2M : ‖localizedDrift Q b k t x - localizedDrift Q b k s x‖ ≤ 2 * M := by
        calc
          ‖localizedDrift Q b k t x - localizedDrift Q b k s x‖
            ≤ ‖localizedDrift Q b k t x‖ + ‖localizedDrift Q b k s x‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (norm_localizedDrift_le hb k t x)
              (norm_localizedDrift_le hb k s x)
          _ = 2 * M := by ring
      have hrpow_le : δ ^ α ≤ |t - s| ^ α :=
        Real.rpow_le_rpow hδ_pos.le hbig hα0.le
      have h1 : 2 * M ≤ (2 * M / δ ^ α) * |t - s| ^ α := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδα_pos]
        exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      exact h2M.trans (h1.trans (mul_le_mul_of_nonneg_right hLk_right hrpow_nonneg))
    · by_cases hboth0 : domainCutoff Q k (t, x) = 0 ∧ domainCutoff Q k (s, x) = 0
      · rw [localizedDrift_def, localizedDrift_def, hboth0.1, hboth0.2, zero_smul, zero_smul,
          sub_self, norm_zero]
        exact mul_nonneg hLk_nonneg hrpow_nonneg
      · have hor : domainCutoff Q k (t, x) ≠ 0 ∨ domainCutoff Q k (s, x) ≠ 0 :=
          not_and_or.mp hboth0
        have hd : dist (t, x) (s, x) = |t - s| := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
        have hdist_lt : dist (t, x) (s, x) < δ := by rwa [hd]
        obtain ⟨htQ, hsQ⟩ := both_mem_of_dist_lt_of_cutoff_ne_zero hdist_lt hor
        have hdecomp : localizedDrift Q b k t x - localizedDrift Q b k s x =
            (domainCutoff Q k (t, x) - domainCutoff Q k (s, x)) • b t x +
              domainCutoff Q k (s, x) • (b t x - b s x) := by
          simp only [localizedDrift_def, sub_smul, smul_sub]
          abel
        have hts_le_rpow : |t - s| ≤ |t - s| ^ α :=
          le_rpow_of_le_one (abs_nonneg _) (hsmall.le.trans hδ_le_one) hα1
        have hcut_hol : |domainCutoff Q k (t, x) - domainCutoff Q k (s, x)| ≤
            S * |t - s| ^ α := by
          calc
            |domainCutoff Q k (t, x) - domainCutoff Q k (s, x)|
              ≤ S * dist (t, x) (s, x) := abs_domainCutoff_sub_le Q k (t, x) (s, x)
            _ = S * |t - s| := by rw [hd]
            _ ≤ S * |t - s| ^ α := mul_le_mul_of_nonneg_left hts_le_rpow hS_pos.le
        calc
          ‖localizedDrift Q b k t x - localizedDrift Q b k s x‖
            ≤ ‖(domainCutoff Q k (t, x) - domainCutoff Q k (s, x)) • b t x‖ +
                ‖domainCutoff Q k (s, x) • (b t x - b s x)‖ := by
              rw [hdecomp]
              exact norm_add_le _ _
          _ = |domainCutoff Q k (t, x) - domainCutoff Q k (s, x)| * ‖b t x‖ +
                domainCutoff Q k (s, x) * ‖b t x - b s x‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs,
                Real.norm_of_nonneg (domainCutoff_nonneg Q k (s, x))]
          _ ≤ (S * |t - s| ^ α) * M + 1 * (L * |t - s| ^ α) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul hcut_hol (hb_norm htQ) (norm_nonneg _) (by positivity)
              · exact mul_le_mul (domainCutoff_le_one Q k (s, x)) (hb_time htQ hsQ)
                  (norm_nonneg _) zero_le_one
          _ = (S * M + L) * |t - s| ^ α := by ring
          _ ≤ L_k * |t - s| ^ α := mul_le_mul_of_nonneg_right hLk_left hrpow_nonneg
  have hglobal : IsParabolicDriftOn Set.univ α M L_k (localizedDrift Q b k) := by
    rw [isParabolicDriftOn_iff]
    exact ⟨hα0, hα1, hM, hLk_nonneg,
      fun t x _ ↦ norm_localizedDrift_le hb k t x,
      fun t x y _ _ ↦ hspace t x y,
      fun t s x _ _ ↦ htime t s x⟩
  exact ⟨L_k, hLk_nonneg, hglobal, norm_localizedDrift_le hb k, hspace, htime,
    fun t x hmem ↦ localizedDrift_eq_of_mem_domainExhaustion b k hmem,
    killingProfile_bounds Q k,
    abs_killingProfile_sub_le_space Q k,
    abs_killingProfile_sub_le_time Q k hα0 hα1,
    mem_closure_domainExhaustion_iff_killingProfile_eq_zero Q k,
    exists_pos_le_killingProfile_of_notMem Q k⟩

end LocalizedDriftAndKilling

/-! ### 3. Lipschitz Forward-Path Regularization and Chapman–Kolmogorov Positivity Chaining -/

section ForwardPathPositivity

/-- **Piecewise-affine Lipschitz forward-path approximation**: if `Q ⊆ ℝ × E` is open, `t < u`, and
`HasForwardPathIn Q t x u y`, there exist `η > 0`, `L_γ : ℝ≥0`, and a piecewise-affine path
`γ_lip : ℝ → E` connecting `x` at `t` to `y` at `u` that is `L_γ`-Lipschitz on `[t, u]` and whose
closed `(η, 3η)` cylinders lie inside `Q` for all `s ∈ [t, u]`. -/
theorem exists_lipschitzOnWith_forwardPathIn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Q : Set (ℝ × E)} (hQ : IsOpen Q) {t u : ℝ} (htu : t < u)
    {x y : E} (hpath : HasForwardPathIn Q t x u y) :
    ∃ (η : ℝ) (L_γ : ℝ≥0) (γ_lip : ℝ → E),
      0 < η ∧
      (γ_lip t = x ∧ γ_lip u = y) ∧
      (∀ s₁ ∈ Icc t u, ∀ s₂ ∈ Icc t u, ‖γ_lip s₁ - γ_lip s₂‖ ≤ (L_γ : ℝ) * |s₁ - s₂|) ∧
      (∀ s ∈ Icc t u, Icc (s - η) (s + η) ×ˢ Metric.closedBall (γ_lip s) (3 * η) ⊆ Q) := by
  obtain ⟨_, γ, hcont, hγt, hγu, hγQ⟩ := hasForwardPathIn_iff.mp hpath
  let K : Set (ℝ × E) := (fun s ↦ (s, γ s)) '' Icc t u
  have hK_comp : IsCompact K :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hcont)
  have hK_sub : K ⊆ Q := by
    rintro _ ⟨s, hs, rfl⟩
    exact hγQ s hs
  obtain ⟨ε, hε_pos, hε_sub⟩ := hK_comp.exists_thickening_subset_open hQ hK_sub
  set η : ℝ := ε / 5
  have hη_pos : 0 < η := by positivity
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((u - t) / δ)
  set N : ℕ := n₀ + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hN_ge_one : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le n₀)
  set h : ℝ := (u - t) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr htu) hN_pos
  have hh_lt_δ : h < δ := by
    rw [div_lt_iff₀ hN_pos]
    have hn_lt : (n₀ : ℝ) < (N : ℝ) := by
      simp [N]
    have hmul := mul_lt_mul_of_pos_right hn_lt hδ_pos
    have hn₀' : u - t < (n₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn₀
    linarith
  let node : ℕ → ℝ := fun j ↦ t + (j : ℝ) * h
  let clampStep : ℕ → ℝ → ℝ := fun j s ↦ max 0 (min h (s - node j))
  let slope : ℕ → E := fun j ↦ h⁻¹ • (γ (node (j + 1)) - γ (node j))
  let γ_lip : ℝ → E := fun s ↦ γ (node 0) + ∑ j ∈ Finset.range N, clampStep j s • slope j
  let L_γ : ℝ≥0 := ∑ j ∈ Finset.range N, ‖slope j‖₊
  have hnode0 : node 0 = t := by simp [node]
  have hnodeN : node N = u := by
    simp only [node, h]
    rw [mul_div_cancel₀ _ hN_pos.ne']
    ring
  have hnode_mem : ∀ m ≤ N, node m ∈ Icc t u := by
    intro m hm
    refine ⟨?_, ?_⟩
    · have hnonneg : 0 ≤ (m : ℝ) * h := by positivity
      linarith [show node m = t + (m : ℝ) * h from rfl]
    · have hm_le : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
      have hmul : (m : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hm_le hh_pos.le
      linarith [show node m = t + (m : ℝ) * h from rfl, hnodeN]
  have hγ_lip_node : ∀ m ≤ N, γ_lip (node m) = γ (node m) := by
    intro m hm
    have hsum_eq : ∑ j ∈ Finset.range N, clampStep j (node m) • slope j =
        ∑ j ∈ Finset.range m, (γ (node (j + 1)) - γ (node j)) := by
      calc
        ∑ j ∈ Finset.range N, clampStep j (node m) • slope j
          = ∑ j ∈ Finset.range m, clampStep j (node m) • slope j := by
            refine (Finset.sum_subset (Finset.range_mono hm) fun j _ hj_not ↦ ?_).symm
            have hmj : m ≤ j :=
              Nat.not_lt.mp fun hlt ↦ hj_not (Finset.mem_range.mpr hlt)
            have hdiff_nonpos : node m - node j ≤ 0 := by
              have hmj_cast : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hmj
              have hsub : node m - node j = ((m : ℝ) - (j : ℝ)) * h := by
                simp only [node]
                ring
              rw [hsub]
              exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmj_cast) hh_pos.le
            have hcl : clampStep j (node m) = 0 :=
              max_eq_left ((min_le_right h _).trans hdiff_nonpos)
            rw [hcl, zero_smul]
        _ = ∑ j ∈ Finset.range m, (γ (node (j + 1)) - γ (node j)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
            have hdiff_ge : h ≤ node m - node j := by
              have h1 : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
              have hsub : node m - node j = ((m : ℝ) - (j : ℝ)) * h := by
                simp only [node]
                ring
              rw [hsub]
              nlinarith [hh_pos]
            have hcl : clampStep j (node m) = h := by
              simp only [clampStep, min_eq_left hdiff_ge, max_eq_right hh_pos.le]
            rw [hcl]
            simp only [slope, smul_smul, mul_inv_cancel₀ hh_pos.ne', one_smul]
    rw [show γ_lip (node m) = γ (node 0) + ∑ j ∈ Finset.range N, clampStep j (node m) • slope j
      from rfl, hsum_eq, Finset.sum_range_sub (fun j ↦ γ (node j)) m, add_sub_cancel]
  have hlip_all : ∀ s₁ s₂ : ℝ, ‖γ_lip s₁ - γ_lip s₂‖ ≤ (L_γ : ℝ) * |s₁ - s₂| := by
    intro s₁ s₂
    have hdiff_sum : γ_lip s₁ - γ_lip s₂ =
        ∑ j ∈ Finset.range N, (clampStep j s₁ - clampStep j s₂) • slope j := by
      simp only [γ_lip, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, sub_smul]
    have hL_coe : (L_γ : ℝ) = ∑ j ∈ Finset.range N, ‖slope j‖ := by
      simp [L_γ]
    rw [hdiff_sum, hL_coe, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm ‖slope j‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hcl := abs_clamp_sub_le h (s₁ - node j) (s₂ - node j)
    rwa [sub_sub_sub_cancel_right] at hcl
  have happrox : ∀ s ∈ Icc t u, ‖γ_lip s - γ s‖ < 2 * η := by
    intro s hs
    set k : ℕ := min (N - 1) ⌊(s - t) / h⌋₊
    have hk_lt_N : k < N := (min_le_left _ _).trans_lt (Nat.sub_lt hN_ge_one zero_lt_one)
    have hk_le_N : k ≤ N := hk_lt_N.le
    have hk1_le_N : k + 1 ≤ N := hk_lt_N
    have hs_ge_node : node k ≤ s := by
      rcases le_total (N - 1) ⌊(s - t) / h⌋₊ with htop | hmid
      · have hk_eq : k = N - 1 := min_eq_left htop
        have hfloor_ge : ((N - 1 : ℕ) : ℝ) ≤ (s - t) / h := by
          have hcast : ((N - 1 : ℕ) : ℝ) ≤ (⌊(s - t) / h⌋₊ : ℝ) := Nat.cast_le.mpr htop
          have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hs.1) hh_pos.le)
          exact hcast.trans hfl
        have hmul := (le_div_iff₀ hh_pos).mp hfloor_ge
        simp only [node, hk_eq]
        linarith
      · have hk_eq : k = ⌊(s - t) / h⌋₊ := min_eq_right hmid
        have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hs.1) hh_pos.le)
        have hmul := (le_div_iff₀ hh_pos).mp hfl
        simp only [node, hk_eq]
        linarith
    have hs_le_node1 : s ≤ node (k + 1) := by
      rcases lt_or_ge ⌊(s - t) / h⌋₊ (N - 1) with hmid | htop
      · have hk_eq : k = ⌊(s - t) / h⌋₊ := min_eq_right hmid.le
        have hlt := Nat.lt_floor_add_one ((s - t) / h)
        have hmul := (div_lt_iff₀ hh_pos).mp hlt
        simp only [node, hk_eq, Nat.cast_add, Nat.cast_one]
        linarith
      · have hk1_eq : k + 1 = N := by
          have hk_eq : k = N - 1 := min_eq_left htop
          omega
        rw [hk1_eq, hnodeN]
        exact hs.2
    have hsingle : γ_lip s - γ_lip (node k) =
        (clampStep k s - clampStep k (node k)) • slope k := by
      have hdiff_sum : γ_lip s - γ_lip (node k) =
          ∑ j ∈ Finset.range N, (clampStep j s - clampStep j (node k)) • slope j := by
        simp only [γ_lip, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, sub_smul]
      rw [hdiff_sum]
      refine Finset.sum_eq_single k (fun j hj hjk ↦ ?_) (fun hnot ↦ ?_)
      · rcases lt_trichotomy j k with hlt | rfl | hgt
        · have hj1_le_k : j + 1 ≤ k := hlt
          have hnode_j1 : node (j + 1) ≤ node k := by
            have hcast : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj1_le_k
            have hmul := mul_le_mul_of_nonneg_right hcast hh_pos.le
            simp only [node] at hmul ⊢
            linarith
          have hk_ge_h : h ≤ node k - node j := by
            have heq : node (j + 1) - node j = h := by
              simp only [node, Nat.cast_add, Nat.cast_one]
              ring
            linarith
          have hs_ge_h : h ≤ s - node j := by linarith
          have hc1 : clampStep j s = h := by
            simp only [clampStep, min_eq_left hs_ge_h, max_eq_right hh_pos.le]
          have hc2 : clampStep j (node k) = h := by
            simp only [clampStep, min_eq_left hk_ge_h, max_eq_right hh_pos.le]
          rw [hc1, hc2, sub_self, zero_smul]
        · exact absurd rfl hjk
        · have hk1_le_j : k + 1 ≤ j := hgt
          have hnode_le_j : node (k + 1) ≤ node j := by
            have hcast : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hk1_le_j
            have hmul := mul_le_mul_of_nonneg_right hcast hh_pos.le
            simp only [node] at hmul ⊢
            linarith
          have hs_nonpos : s - node j ≤ 0 := by linarith
          have hk_nonpos : node k - node j ≤ 0 := by linarith
          have hc1 : clampStep j s = 0 :=
            max_eq_left ((min_le_right h _).trans hs_nonpos)
          have hc2 : clampStep j (node k) = 0 :=
            max_eq_left ((min_le_right h _).trans hk_nonpos)
          rw [hc1, hc2, sub_self, zero_smul]
      · exact absurd (Finset.mem_range.mpr hk_lt_N) hnot
    have hcl_s : clampStep k s = s - node k := by
      have h0 : 0 ≤ s - node k := sub_nonneg.mpr hs_ge_node
      have hh_le : s - node k ≤ h := by
        have heq : node (k + 1) - node k = h := by
          simp only [node, Nat.cast_add, Nat.cast_one]
          ring
        linarith
      simp only [clampStep, min_eq_right hh_le, max_eq_right h0]
    have hcl_k : clampStep k (node k) = 0 := by
      simp [clampStep]
    have hlip_sub_node : ‖γ_lip s - γ (node k)‖ ≤ ‖γ (node (k + 1)) - γ (node k)‖ := by
      have hsub_eq : γ_lip s - γ (node k) =
          ((s - node k) * h⁻¹) • (γ (node (k + 1)) - γ (node k)) := by
        rw [hγ_lip_node k hk_le_N] at hsingle
        rw [hsingle, hcl_s, hcl_k, sub_zero]
        simp only [slope, smul_smul]
      have hratio_nonneg : 0 ≤ (s - node k) * h⁻¹ :=
        mul_nonneg (sub_nonneg.mpr hs_ge_node) (inv_nonneg.mpr hh_pos.le)
      have hratio_le_one : (s - node k) * h⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hh_pos]
        have heq : node (k + 1) - node k = h := by
          simp only [node, Nat.cast_add, Nat.cast_one]
          ring
        linarith
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg hratio_nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) hratio_le_one
    have hstep_uc : ‖γ (node (k + 1)) - γ (node k)‖ < η := by
      rw [← dist_eq_norm]
      refine hδ (node (k + 1)) (hnode_mem (k + 1) hk1_le_N) (node k) (hnode_mem k hk_le_N) ?_
      have heq : dist (node (k + 1)) (node k) = h := by
        rw [Real.dist_eq, show node (k + 1) - node k = h by
          simp only [node, Nat.cast_add, Nat.cast_one]
          ring, abs_of_pos hh_pos]
      rwa [heq]
    have hs_uc : ‖γ (node k) - γ s‖ < η := by
      rw [← dist_eq_norm]
      refine hδ (node k) (hnode_mem k hk_le_N) s hs ?_
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_ge_node)]
      have heq : node (k + 1) - node k = h := by
        simp only [node, Nat.cast_add, Nat.cast_one]
        ring
      linarith
    calc
      ‖γ_lip s - γ s‖
        ≤ ‖γ_lip s - γ (node k)‖ + ‖γ (node k) - γ s‖ := by
          simpa only [dist_eq_norm] using dist_triangle (γ_lip s) (γ (node k)) (γ s)
      _ < η + η := add_lt_add (hlip_sub_node.trans_lt hstep_uc) hs_uc
      _ = 2 * η := by ring
  refine ⟨η, L_γ, γ_lip, hη_pos, ?_, fun s₁ _ s₂ _ ↦ hlip_all s₁ s₂, fun s hs q hq ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [← hnode0, hγ_lip_node 0 (Nat.zero_le N), hnode0, hγt]
    · rw [← hnodeN, hγ_lip_node N le_rfl, hnodeN, hγu]
  · refine hε_sub (Metric.mem_thickening_iff.mpr ⟨(s, γ s), ⟨s, hs, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · have ht1 : q.1 - s ≤ η := by linarith [hq.1.2]
      have ht2 : -η ≤ q.1 - s := by linarith [hq.1.1]
      have habs : |q.1 - s| ≤ η := abs_le.mpr ⟨ht2, ht1⟩
      rw [Real.dist_eq]
      have h5 : η < ε := by
        simp only [η]
        linarith
      exact habs.trans_lt h5
    · have hball : dist q.2 (γ_lip s) ≤ 3 * η := Metric.mem_closedBall.mp hq.2
      have hap : dist (γ_lip s) (γ s) < 2 * η := by
        rw [dist_eq_norm]
        exact happrox s hs
      have htri := dist_triangle q.2 (γ_lip s) (γ s)
      have h5 : 5 * η = ε := by
        simp only [η]
        ring
      linarith

/-- **Chapman–Kolmogorov forward-path positivity chaining**: if `p` is a parabolic Dirichlet
fundamental solution on an open set `Q ⊆ ℝ × EuclideanSpace ℝ ι` whose Chapman–Kolmogorov product
integrands are Lebesgue integrable and which satisfies short-time strict positivity on every
compactly contained `(r, 3r)` cylinder inside `Q`, then `0 < p t x u y` whenever `t < u` and
`HasForwardPathIn Q t x u y`. -/
theorem pos_of_hasForwardPathIn_of_local_pos {ι : Type*} [Fintype ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsOpen Q)
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {p : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → ℝ}
    (hp : IsParabolicDirichletFundamentalSolution Q b p)
    (hck_int : ∀ ⦃t s u : ℝ⦄ ⦃x y : EuclideanSpace ℝ ι⦄,
      t < s → s < u → (t, x) ∈ Q → (u, y) ∈ Q →
      Integrable (fun z : EuclideanSpace ℝ ι ↦ p t x s z * p s z u y))
    (hlocal : ∀ (t_c : ℝ) (x_c : EuclideanSpace ℝ ι) (r : ℝ),
      0 < r →
      Icc (t_c - r) (t_c + r) ×ˢ Metric.closedBall x_c (3 * r) ⊆ Q →
      ∃ τ_pos > 0, ∀ ⦃s₀ s₁ : ℝ⦄,
        s₀ ∈ Icc (t_c - r / 2) (t_c + r / 2) →
        s₁ ∈ Icc (t_c - r / 2) (t_c + r / 2) →
        s₀ < s₁ → s₁ - s₀ ≤ τ_pos →
        ∀ ⦃z w : EuclideanSpace ℝ ι⦄,
          z ∈ Metric.ball x_c r → w ∈ Metric.ball x_c r →
          ‖w - z‖ ≤ 2 * Real.sqrt (s₁ - s₀) →
          0 < p s₀ z s₁ w) :
    ∀ ⦃t u : ℝ⦄ ⦃x y : EuclideanSpace ℝ ι⦄,
      t < u → HasForwardPathIn Q t x u y → 0 < p t x u y := by
  intro t u x y htu hpath
  obtain ⟨η, L_γ, γ, hη_pos, ⟨hγt, hγu⟩, hγ_lip, hγ_cyl⟩ :=
    exists_lipschitzOnWith_forwardPathIn hQ htu hpath
  set L1 : ℝ := (L_γ : ℝ) + 1
  have hL1_pos : 0 < L1 := by positivity
  have h1_le_L1 : 1 ≤ L1 := le_add_of_nonneg_left L_γ.coe_nonneg
  have hL_le_L1 : (L_γ : ℝ) ≤ L1 := by
    simp only [L1]
    linarith
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((u - t) / ((η / 4) / L1))
  set K : ℕ := k₀ + 1
  have hK_pos : 0 < (K : ℝ) := by positivity
  set Δ : ℝ := (u - t) / (K : ℝ)
  have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr htu) hK_pos
  have hL1_Δ : L1 * Δ ≤ η / 4 := by
    have hlt_K : (u - t) / ((η / 4) / L1) < (K : ℝ) := by
      have hk_lt : (k₀ : ℝ) < (K : ℝ) := by simp [K]
      exact hk₀.trans hk_lt
    have hdiv_pos : 0 < (η / 4) / L1 := by positivity
    have h1 : u - t < (K : ℝ) * ((η / 4) / L1) := (div_lt_iff₀ hdiv_pos).mp hlt_K
    rw [mul_comm] at h1
    have h2 : Δ < (η / 4) / L1 := (div_lt_iff₀ hK_pos).mpr h1
    have h3 : Δ * L1 < η / 4 := (lt_div_iff₀ hL1_pos).mp h2
    linarith
  have hΔ_le : Δ ≤ η / 4 := by
    have h1 : 1 * Δ ≤ L1 * Δ := mul_le_mul_of_nonneg_right h1_le_L1 hΔ_pos.le
    linarith
  let c : Fin (K + 1) → ℝ := fun i ↦ t + (i.1 : ℝ) * Δ
  have hc_mem : ∀ i : Fin (K + 1), c i ∈ Icc t u := by
    intro i
    refine ⟨?_, ?_⟩
    · have h0 : 0 ≤ (i.1 : ℝ) * Δ := by positivity
      linarith [show c i = t + (i.1 : ℝ) * Δ from rfl]
    · have hi_le : (i.1 : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ i.2
      have hmul : (i.1 : ℝ) * Δ ≤ (K : ℝ) * Δ :=
        mul_le_mul_of_nonneg_right hi_le hΔ_pos.le
      have hKΔ : (K : ℝ) * Δ = u - t := mul_div_cancel₀ _ hK_pos.ne'
      linarith [show c i = t + (i.1 : ℝ) * Δ from rfl]
  have hloc_i : ∀ i : Fin (K + 1),
      ∃ τ_pos > 0, ∀ ⦃s₀ s₁ : ℝ⦄,
        s₀ ∈ Icc (c i - η / 2) (c i + η / 2) →
        s₁ ∈ Icc (c i - η / 2) (c i + η / 2) →
        s₀ < s₁ → s₁ - s₀ ≤ τ_pos →
        ∀ ⦃z w : EuclideanSpace ℝ ι⦄,
          z ∈ Metric.ball (γ (c i)) η → w ∈ Metric.ball (γ (c i)) η →
          ‖w - z‖ ≤ 2 * Real.sqrt (s₁ - s₀) →
          0 < p s₀ z s₁ w :=
    fun i ↦ hlocal (c i) (γ (c i)) η hη_pos (hγ_cyl (c i) (hc_mem i))
  let τ_fn : Fin (K + 1) → ℝ := fun i ↦ Classical.choose (hloc_i i)
  have hτ_pos : ∀ i : Fin (K + 1), 0 < τ_fn i :=
    fun i ↦ (Classical.choose_spec (hloc_i i)).1
  have hτ_spec : ∀ (i : Fin (K + 1)) ⦃s₀ s₁ : ℝ⦄,
      s₀ ∈ Icc (c i - η / 2) (c i + η / 2) →
      s₁ ∈ Icc (c i - η / 2) (c i + η / 2) →
      s₀ < s₁ → s₁ - s₀ ≤ τ_fn i →
      ∀ ⦃z w : EuclideanSpace ℝ ι⦄,
        z ∈ Metric.ball (γ (c i)) η → w ∈ Metric.ball (γ (c i)) η →
        ‖w - z‖ ≤ 2 * Real.sqrt (s₁ - s₀) →
        0 < p s₀ z s₁ w :=
    fun i ↦ (Classical.choose_spec (hloc_i i)).2
  set τ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty τ_fn
  have hτ_min_pos : 0 < τ_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hτ_pos i
  set τ_cap : ℝ :=
    min (min τ_min ((η / 4) / L1)) (min ((η / 2) ^ 2) ((1 / 4) / L1 ^ 2))
  have hτ_cap_pos : 0 < τ_cap := by positivity
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((u - t) / τ_cap)
  set N : ℕ := m₀ + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hN_ge_one : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le m₀)
  set τ : ℝ := (u - t) / (N : ℝ)
  have hτ_pos_step : 0 < τ := div_pos (sub_pos.mpr htu) hN_pos
  have hτ_le_cap : τ ≤ τ_cap := by
    have hlt_N : (u - t) / τ_cap < (N : ℝ) := by
      have hm_lt : (m₀ : ℝ) < (N : ℝ) := by simp [N]
      exact hm₀.trans hm_lt
    have h1 : u - t < (N : ℝ) * τ_cap := (div_lt_iff₀ hτ_cap_pos).mp hlt_N
    rw [mul_comm] at h1
    exact ((div_lt_iff₀ hN_pos).mpr h1).le
  have hτ_le_min : τ ≤ τ_min :=
    hτ_le_cap.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hL1_τ : L1 * τ ≤ η / 4 := by
    have hle : τ ≤ (η / 4) / L1 :=
      hτ_le_cap.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hmul : τ * L1 ≤ η / 4 := (le_div_iff₀ hL1_pos).mp hle
    linarith
  have hτ_le_quarter : τ ≤ η / 4 := by
    have h1 : 1 * τ ≤ L1 * τ := mul_le_mul_of_nonneg_right h1_le_L1 hτ_pos_step.le
    linarith
  have hsqrt_τ_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ_pos_step
  have hsqrt_τ_le : Real.sqrt τ ≤ η / 2 := by
    have hsq : τ ≤ (η / 2) ^ 2 :=
      hτ_le_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc
      Real.sqrt τ ≤ Real.sqrt ((η / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = η / 2 := Real.sqrt_sq (by positivity)
  have hL_τ_le_sqrt : (L_γ : ℝ) * τ ≤ (1 / 2) * Real.sqrt τ := by
    have hsq : L1 ^ 2 * τ ≤ 1 / 4 := by
      have hle : τ ≤ (1 / 4) / L1 ^ 2 :=
        hτ_le_cap.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hmul : τ * L1 ^ 2 ≤ 1 / 4 :=
        (le_div_iff₀ (by positivity : 0 < L1 ^ 2)).mp hle
      linarith
    have hprod_sq : (L1 * Real.sqrt τ) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hτ_pos_step.le]
      linarith
    have hL1_sqrt : L1 * Real.sqrt τ ≤ 1 / 2 := by
      have hsqrt_le := Real.sqrt_le_sqrt hprod_sq
      rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at hsqrt_le
      exact hsqrt_le
    calc
      (L_γ : ℝ) * τ ≤ L1 * τ := mul_le_mul_of_nonneg_right hL_le_L1 hτ_pos_step.le
      _ = (L1 * Real.sqrt τ) * Real.sqrt τ := by
          rw [mul_assoc, Real.mul_self_sqrt hτ_pos_step.le]
      _ ≤ (1 / 2) * Real.sqrt τ := mul_le_mul_of_nonneg_right hL1_sqrt hsqrt_τ_pos.le
  let gridT : ℕ → ℝ := fun j ↦ t + (j : ℝ) * τ
  have hgridT_zero : gridT 0 = t := by simp [gridT]
  have hgridT_N : gridT N = u := by
    simp only [gridT, τ]
    rw [mul_div_cancel₀ _ hN_pos.ne']
    ring
  have hgridT_mem : ∀ j ≤ N, gridT j ∈ Icc t u := by
    intro j hj
    refine ⟨?_, ?_⟩
    · have h0 : 0 ≤ (j : ℝ) * τ := by positivity
      linarith [show gridT j = t + (j : ℝ) * τ from rfl]
    · have hj_le : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
      have hmul : (j : ℝ) * τ ≤ (N : ℝ) * τ :=
        mul_le_mul_of_nonneg_right hj_le hτ_pos_step.le
      linarith [show gridT j = t + (j : ℝ) * τ from rfl, hgridT_N]
  have hball_in_Q : ∀ j ≤ N, ∀ w ∈ Metric.ball (γ (gridT j)) ((1 / 2) * Real.sqrt τ),
      (gridT j, w) ∈ Q := by
    intro j hj w hw
    refine hγ_cyl (gridT j) (hgridT_mem j hj) ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [Metric.mem_closedBall]
    have hw_lt : dist w (γ (gridT j)) < (1 / 2) * Real.sqrt τ := Metric.mem_ball.mp hw
    linarith [hsqrt_τ_le, hη_pos]
  have hone_step : ∀ j < N,
      ∀ z ∈ Metric.ball (γ (gridT j)) ((1 / 2) * Real.sqrt τ),
      ∀ w ∈ Metric.ball (γ (gridT (j + 1))) ((1 / 2) * Real.sqrt τ),
      0 < p (gridT j) z (gridT (j + 1)) w := by
    intro j hj z hz w hw
    have hj_le : j ≤ N := hj.le
    have hj1_le : j + 1 ≤ N := hj
    have hs₀_mem : gridT j ∈ Icc t u := hgridT_mem j hj_le
    have hs₁_mem : gridT (j + 1) ∈ Icc t u := hgridT_mem (j + 1) hj1_le
    have hstep_diff : gridT (j + 1) - gridT j = τ := by
      simp only [gridT, Nat.cast_add, Nat.cast_one]
      ring
    set idx : ℕ := min K ⌊(gridT j - t) / Δ⌋₊
    let i : Fin (K + 1) := ⟨idx, Nat.lt_succ_of_le (min_le_left _ _)⟩
    have hci_le_s₀ : c i ≤ gridT j := by
      rcases le_total K ⌊(gridT j - t) / Δ⌋₊ with htop | hmid
      · have hi_eq : idx = K := min_eq_left htop
        have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hs₀_mem.1) hΔ_pos.le)
        have hK_le : (K : ℝ) ≤ (gridT j - t) / Δ :=
          (Nat.cast_le.mpr htop).trans hfl
        have hmul := (le_div_iff₀ hΔ_pos).mp hK_le
        simp only [c, i, hi_eq]
        linarith
      · have hi_eq : idx = ⌊(gridT j - t) / Δ⌋₊ := min_eq_right hmid
        have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hs₀_mem.1) hΔ_pos.le)
        have hmul := (le_div_iff₀ hΔ_pos).mp hfl
        simp only [c, i, hi_eq]
        linarith
    have hs₀_le_ci_add : gridT j ≤ c i + Δ := by
      rcases lt_or_ge ⌊(gridT j - t) / Δ⌋₊ K with hmid | htop
      · have hi_eq : idx = ⌊(gridT j - t) / Δ⌋₊ := min_eq_right hmid.le
        have hlt := Nat.lt_floor_add_one ((gridT j - t) / Δ)
        have hmul := (div_lt_iff₀ hΔ_pos).mp hlt
        simp only [c, i, hi_eq]
        linarith
      · have hi_eq : idx = K := min_eq_left htop
        have hKΔ : (K : ℝ) * Δ = u - t := mul_div_cancel₀ _ hK_pos.ne'
        simp only [c, i, hi_eq]
        linarith [hs₀_mem.2, hΔ_pos]
    have hs₀_in : gridT j ∈ Icc (c i - η / 2) (c i + η / 2) :=
      ⟨by linarith [hη_pos], by linarith [hΔ_le]⟩
    have hs₁_in : gridT (j + 1) ∈ Icc (c i - η / 2) (c i + η / 2) :=
      ⟨by linarith [hη_pos, hstep_diff, hτ_pos_step],
        by linarith [hstep_diff, hΔ_le, hτ_le_quarter]⟩
    have hs₀_lt_s₁ : gridT j < gridT (j + 1) := by linarith [hstep_diff, hτ_pos_step]
    have hdiff_le_τi : gridT (j + 1) - gridT j ≤ τ_fn i := by
      rw [hstep_diff]
      exact hτ_le_min.trans (Finset.inf'_le τ_fn (Finset.mem_univ i))
    have hγ_s₀_ci : ‖γ (gridT j) - γ (c i)‖ ≤ η / 4 := by
      have hlip := hγ_lip (gridT j) hs₀_mem (c i) (hc_mem i)
      have habs : |gridT j - c i| ≤ Δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hci_le_s₀)]
        linarith
      calc
        ‖γ (gridT j) - γ (c i)‖ ≤ (L_γ : ℝ) * |gridT j - c i| := hlip
        _ ≤ L1 * Δ := mul_le_mul hL_le_L1 habs (abs_nonneg _) hL1_pos.le
        _ ≤ η / 4 := hL1_Δ
    have hγ_step_quarter : ‖γ (gridT (j + 1)) - γ (gridT j)‖ ≤ η / 4 := by
      have hlip := hγ_lip (gridT (j + 1)) hs₁_mem (gridT j) hs₀_mem
      rw [hstep_diff, abs_of_pos hτ_pos_step] at hlip
      exact hlip.trans ((mul_le_mul_of_nonneg_right hL_le_L1 hτ_pos_step.le).trans hL1_τ)
    have hγ_step_sqrt : ‖γ (gridT (j + 1)) - γ (gridT j)‖ ≤ (1 / 2) * Real.sqrt τ := by
      have hlip := hγ_lip (gridT (j + 1)) hs₁_mem (gridT j) hs₀_mem
      rw [hstep_diff, abs_of_pos hτ_pos_step] at hlip
      exact hlip.trans hL_τ_le_sqrt
    have hz_ball : z ∈ Metric.ball (γ (c i)) η := by
      rw [Metric.mem_ball]
      have hz_lt : dist z (γ (gridT j)) < (1 / 2) * Real.sqrt τ := Metric.mem_ball.mp hz
      have htri := dist_triangle z (γ (gridT j)) (γ (c i))
      rw [dist_eq_norm (γ (gridT j))] at htri
      linarith [hsqrt_τ_le, hη_pos]
    have hw_ball : w ∈ Metric.ball (γ (c i)) η := by
      rw [Metric.mem_ball]
      have hw_lt : dist w (γ (gridT (j + 1))) < (1 / 2) * Real.sqrt τ := Metric.mem_ball.mp hw
      have htri1 := dist_triangle w (γ (gridT (j + 1))) (γ (gridT j))
      have htri2 := dist_triangle (γ (gridT (j + 1))) (γ (gridT j)) (γ (c i))
      rw [dist_eq_norm (γ (gridT (j + 1))) (γ (gridT j)),
        dist_eq_norm (γ (gridT j)) (γ (c i))] at htri2
      have htri := dist_triangle w (γ (gridT (j + 1))) (γ (c i))
      linarith [hsqrt_τ_le, hη_pos]
    have hwz_norm : ‖w - z‖ ≤ 2 * Real.sqrt (gridT (j + 1) - gridT j) := by
      rw [hstep_diff, ← dist_eq_norm]
      have hw_lt : dist w (γ (gridT (j + 1))) < (1 / 2) * Real.sqrt τ := Metric.mem_ball.mp hw
      have hz_lt : dist (γ (gridT j)) z < (1 / 2) * Real.sqrt τ := by
        rw [dist_comm]
        exact Metric.mem_ball.mp hz
      have htri1 := dist_triangle w (γ (gridT (j + 1))) z
      have htri2 := dist_triangle (γ (gridT (j + 1))) (γ (gridT j)) z
      rw [dist_eq_norm (γ (gridT (j + 1))) (γ (gridT j))] at htri2
      linarith [hsqrt_τ_pos]
    exact hτ_spec i hs₀_in hs₁_in hs₀_lt_s₁ hdiff_le_τi hz_ball hw_ball hwz_norm
  have hchain : ∀ m : ℕ, m < N →
      ∀ w ∈ Metric.ball (γ (gridT (m + 1))) ((1 / 2) * Real.sqrt τ),
      0 < p t x (gridT (m + 1)) w := by
    intro m
    induction m with
    | zero =>
      intro hm w hw
      have hx_in : x ∈ Metric.ball (γ (gridT 0)) ((1 / 2) * Real.sqrt τ) := by
        rw [hgridT_zero, hγt]
        exact Metric.mem_ball_self (by positivity)
      have hstep := hone_step 0 hm x hx_in w hw
      rwa [hgridT_zero] at hstep
    | succ m ih =>
      intro hm1 w hw
      have hm : m < N := Nat.lt_of_succ_lt hm1
      set s : ℝ := gridT (m + 1)
      set s' : ℝ := gridT (m + 2)
      have hts : t < s := by
        have hpos_m : 0 < ((m + 1 : ℕ) : ℝ) * τ := by positivity
        linarith [show s = t + ((m + 1 : ℕ) : ℝ) * τ from rfl]
      have hss' : s < s' := by
        have hdiff : s' - s = τ := by
          simp only [s, s', gridT, Nat.cast_add, Nat.cast_one]
          ring
        linarith
      have hxQ : (t, x) ∈ Q := hpath.mem_left
      have hwQ : (s', w) ∈ Q := hball_in_Q (m + 2) hm1 w hw
      rw [hp.chapman_kolmogorov hts hss' hxQ hwQ]
      have hf_nonneg : ∀ z : EuclideanSpace ℝ ι, 0 ≤ p t x s z * p s z s' w :=
        fun z ↦ mul_nonneg (hp.nonneg t x s z) (hp.nonneg s z s' w)
      have hf_int : Integrable (fun z : EuclideanSpace ℝ ι ↦ p t x s z * p s z s' w) :=
        hck_int hts hss' hxQ hwQ
      rw [integral_pos_iff_support_of_nonneg hf_nonneg hf_int]
      set B : Set (EuclideanSpace ℝ ι) := Metric.ball (γ s) ((1 / 2) * Real.sqrt τ)
      have hB_pos : 0 < volume B :=
        Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by positivity))
      have hB_sub : B ⊆ Function.support (fun z ↦ p t x s z * p s z s' w) := by
        intro z hz
        exact (mul_pos (ih hm z hz) (hone_step (m + 1) hm1 z hz w hw)).ne'
      exact hB_pos.trans_le (measure_mono hB_sub)
  have hm_last : N - 1 < N := Nat.sub_lt hN_ge_one zero_lt_one
  have hsucc_last : N - 1 + 1 = N := Nat.sub_add_cancel hN_ge_one
  have hy_in : y ∈ Metric.ball (γ (gridT (N - 1 + 1))) ((1 / 2) * Real.sqrt τ) := by
    rw [hsucc_last, hgridT_N, hγu]
    exact Metric.mem_ball_self (by positivity)
  have hfinal := hchain (N - 1) hm_last y hy_in
  rwa [hsucc_last, hgridT_N] at hfinal

/-- **Chapman–Kolmogorov positivity chaining under slice upper bounds**: specialization of
`pos_of_hasForwardPathIn_of_local_pos` when for every `s < u` and `(u, y) ∈ Q` the backward slice
`z ↦ p s z u y` is bounded above (as provided by Aronson/Gaussian upper bounds). -/
theorem pos_of_hasForwardPathIn_of_cylinder_lower_bound {ι : Type*} [Fintype ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsOpen Q)
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {p : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → ℝ}
    (hp : IsParabolicDirichletFundamentalSolution Q b p)
    (hbdd : ∀ ⦃s u : ℝ⦄ ⦃y : EuclideanSpace ℝ ι⦄,
      s < u → (u, y) ∈ Q → ∃ C : ℝ, ∀ z : EuclideanSpace ℝ ι, p s z u y ≤ C)
    (hlocal : ∀ (t_c : ℝ) (x_c : EuclideanSpace ℝ ι) (r : ℝ),
      0 < r →
      Icc (t_c - r) (t_c + r) ×ˢ Metric.closedBall x_c (3 * r) ⊆ Q →
      ∃ τ_pos > 0, ∀ ⦃s₀ s₁ : ℝ⦄,
        s₀ ∈ Icc (t_c - r / 2) (t_c + r / 2) →
        s₁ ∈ Icc (t_c - r / 2) (t_c + r / 2) →
        s₀ < s₁ → s₁ - s₀ ≤ τ_pos →
        ∀ ⦃z w : EuclideanSpace ℝ ι⦄,
          z ∈ Metric.ball x_c r → w ∈ Metric.ball x_c r →
          ‖w - z‖ ≤ 2 * Real.sqrt (s₁ - s₀) →
          0 < p s₀ z s₁ w) :
    ∀ ⦃t u : ℝ⦄ ⦃x y : EuclideanSpace ℝ ι⦄,
      t < u → HasForwardPathIn Q t x u y → 0 < p t x u y := by
  refine pos_of_hasForwardPathIn_of_local_pos hQ hp (fun t s u x y hts hsu hx hy ↦ ?_) hlocal
  obtain ⟨C, hC⟩ := hbdd hsu hy
  set C₀ : ℝ := max C 0
  have hg_int : Integrable (fun z : EuclideanSpace ℝ ι ↦ C₀ * p t x s z) :=
    (hp.integrable hts hx).const_mul C₀
  have hm_map1 : Measurable (fun z : EuclideanSpace ℝ ι ↦ ((t, x), (s, z))) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hm_map2 : Measurable (fun z : EuclideanSpace ℝ ι ↦ ((s, z), (u, y))) :=
    (measurable_const.prodMk measurable_id).prodMk measurable_const
  have hm1 : Measurable (fun z : EuclideanSpace ℝ ι ↦ p t x s z) :=
    hp.measurable.comp hm_map1
  have hm2 : Measurable (fun z : EuclideanSpace ℝ ι ↦ p s z u y) :=
    hp.measurable.comp hm_map2
  refine hg_int.mono' (hm1.mul hm2).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  have hp1 : 0 ≤ p t x s z := hp.nonneg t x s z
  have hp2 : 0 ≤ p s z u y := hp.nonneg s z u y
  have hp2_le : p s z u y ≤ C₀ := (hC z).trans (le_max_left C 0)
  rw [Real.norm_of_nonneg (mul_nonneg hp1 hp2), mul_comm C₀]
  exact mul_le_mul_of_nonneg_left hp2_le hp1

end ForwardPathPositivity

end TauCeti.PDE
