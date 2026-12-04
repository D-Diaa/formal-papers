module

public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.MeasureTheory.OptimalTransport.Chain
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Weak-Harris Wasserstein Exponential Ergodicity for Markov Kernels and Semigroups

This module proves the Hairer–Mattingly–Scheutzow (2011) / Butkovsky (2014) weak-Harris
Wasserstein exponential ergodicity theory under standard Lean axioms for discrete-time Markov
kernels and continuous-time Markov semigroups on a complete separable metric space:

1. **Cost Wasserstein distance and weighted Hölder cost** (`ProbabilityTheory.costWasserstein`,
   `ProbabilityTheory.weightedHolderCost`): Kantorovich optimal transport cost
   `TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2)) μ ν` for a real cost function `c`,
   together with the Hairer–Mattingly–Scheutzow weighted Hölder cost
   `(d x y) ^ ε * (1 + β * V x + β * V y) ^ (1 - ε)`.
2. **Duality lifting for Markov kernels**: on a Polish Borel space, for any cost `c` with
   lower-semicontinuous `ENNReal.ofReal` lift (and `weightedHolderCost d V β ε` via Polish
   Borel topology refinement when `V` is merely Borel measurable), a pointwise kernel contraction
   `costWasserstein c (κ x) (κ y) ≤ ENNReal.ofReal ρ * ENNReal.ofReal (c x y)` lifts to measures
   `costWasserstein c (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ ENNReal.ofReal ρ * costWasserstein c μ ν` via strong
   Kantorovich duality over bounded continuous potentials, with zero measurable-selection axiom.
3. **One-step and iterated contraction under weak-Harris hypotheses**: combining geometric
   Foster–Lyapunov drift `∫ V ∂(κ x) ≤ γV * V x + KV` (`V ≥ 1`, `γV ∈ [0, 1)`, `KV ≥ 0`), local
   `d`-contraction on `{d x y < 1}`, and a `d`-small sublevel set `{V ≤ R}` with
   `R > 2 * KV / (1 - γV)`, Hölder's inequality across couplings produces `β > 0` and
   `ρ ∈ (0, 1)` giving pointwise, measure-level, and `n`-step contraction in
   `costWasserstein (weightedHolderCost d V β ε)`, as well as global `1`-Lipschitzness of `κ` in
   `costWasserstein d`.
4. **Discrete-time weak-Harris existence, uniqueness, and geometric convergence**: assuming `d`
   dominates the truncated ambient metric `min (dist x y) 1 ≤ c₀ * d x y`, countable gluing of
   near-optimal couplings produces a unique `κ`-invariant probability measure `π` with
   `Integrable V π` and `∫ V ∂π ≤ KV / (1 - γV)`, and for every `ε ∈ (0, 1)` geometric convergence
   `(costWasserstein d ((κ ^ n) x) π).toReal ≤ C * ρ ^ n * (V x) ^ (1 - ε)` (and for `d ^ ε`).
5. **Continuous-time Markov semigroup lifting**: for a continuous-time Markov semigroup `P` whose
   skeleton `P t₀` (`t₀ > 0`) satisfies the discrete-time weak-Harris hypotheses together with a
   uniform short-time `costWasserstein d`-Lipschitz bound on `[0, t₀]`, `P` admits a unique
   semigroup-invariant probability measure `π` and exponential convergence
   `(costWasserstein d (P t x) π).toReal ≤ C * Real.exp (-ξ * t) * (V x) ^ (1 - ε)`.
6. **Nontrivial positive and negative witnesses on `ℝ`**: explicit continuous-time reset semigroup
   on `ℝ` with `d x y = min (dist x y) 1` and nonconstant Lyapunov function `V x = 1 + |x|`
   witnessing all hypotheses and exponential convergence, alongside `Kernel.id` on `ℝ` refuting
   invariant-measure uniqueness when contraction / `d`-smallness is dropped.

## Main declarations

* `ProbabilityTheory.costWasserstein`, `ProbabilityTheory.costWasserstein_def`,
  `ProbabilityTheory.costWasserstein_dirac_dirac`, `ProbabilityTheory.costWasserstein_self`,
  `ProbabilityTheory.costWasserstein_comm`, `ProbabilityTheory.costWasserstein_mono`,
  `ProbabilityTheory.costWasserstein_const_mul`, `ProbabilityTheory.costWasserstein_le_lintegral`,
  `ProbabilityTheory.costWasserstein_triangle`, `ProbabilityTheory.costWasserstein_eq_zero_iff`:
  Kantorovich transport distance for real costs.
* `ProbabilityTheory.weightedHolderCost`, `ProbabilityTheory.weightedHolderCost_def`,
  `ProbabilityTheory.weightedHolderCost_apply`, `ProbabilityTheory.weightedHolderCost_nonneg`,
  `ProbabilityTheory.weightedHolderCost_self`, `ProbabilityTheory.weightedHolderCost_comm`,
  `ProbabilityTheory.rpow_le_weightedHolderCost`, `ProbabilityTheory.dist_le_weightedHolderCost`:
  weighted Hölder transport cost.
* `ProbabilityTheory.costWasserstein_comp_le_mul_of_lowerSemicontinuous`,
  `ProbabilityTheory.costWasserstein_comp_le_mul_of_weightedHolderCost`: duality-based lifting of
  pointwise kernel transport bounds to measure pushforwards.
* `ProbabilityTheory.costWasserstein_weightedHolderCost_contraction_pointwise`,
  `ProbabilityTheory.costWasserstein_weightedHolderCost_comp_contraction`,
  `ProbabilityTheory.costWasserstein_weightedHolderCost_pow_comp_contraction`,
  `ProbabilityTheory.costWasserstein_comp_le_of_local_contraction`: one-step, measure-level, and
  iterated weak-Harris contraction and global `1`-Lipschitzness in `costWasserstein d`.
* `ProbabilityTheory.existsUnique_invariant_geometric_ergodic_of_weak_harris`: discrete-time
  Hairer–Mattingly–Scheutzow / Butkovsky weak-Harris Wasserstein geometric ergodicity theorem.
* `ProbabilityTheory.existsUnique_invariant_exponential_ergodic_of_semigroup_weak_harris`:
  continuous-time Markov semigroup weak-Harris Wasserstein exponential ergodicity theorem.
* `ProbabilityTheory.exists_semigroup_weak_harris_exponential_ergodic_real`,
  `ProbabilityTheory.not_unique_invariant_id_real`: nontrivial positive and negative witnesses on
  `ℝ`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Cost Wasserstein Distance and Weighted Hölder Cost -/

section CostWasserstein

variable {X : Type*} [MeasurableSpace X]

/-- **Cost Wasserstein distance** between two measures `μ, ν` on `X` for a real-valued cost
`c : X → X → ℝ`: the Kantorovich optimal transport cost
`TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2)) μ ν`. -/
@[expose]
def costWasserstein (c : X → X → ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  TauCeti.transportCost (fun z : X × X ↦ ENNReal.ofReal (c z.1 z.2)) μ ν

/-- Definitional unfolding of `ProbabilityTheory.costWasserstein`. -/
theorem costWasserstein_def (c : X → X → ℝ) (μ ν : Measure X) :
    costWasserstein c μ ν =
      TauCeti.transportCost (fun z : X × X ↦ ENNReal.ofReal (c z.1 z.2)) μ ν := rfl

/-- Evaluation of `costWasserstein` on two Dirac measures when the cost is jointly measurable. -/
@[simp, grind =]
theorem costWasserstein_dirac_dirac {c : X → X → ℝ} (hc : Measurable (Function.uncurry c))
    (x y : X) :
    costWasserstein c (Measure.dirac x) (Measure.dirac y) = ENNReal.ofReal (c x y) := by
  rw [costWasserstein_def]
  exact TauCeti.transportCost_dirac_dirac (ENNReal.measurable_ofReal.comp hc) x y

/-- Monotonicity of `costWasserstein` in the cost function. -/
theorem costWasserstein_mono {c₁ c₂ : X → X → ℝ} (hle : ∀ x y, c₁ x y ≤ c₂ x y)
    (μ ν : Measure X) :
    costWasserstein c₁ μ ν ≤ costWasserstein c₂ μ ν :=
  TauCeti.transportCost_mono fun z ↦ ENNReal.ofReal_le_ofReal (hle z.1 z.2)

/-- Symmetry of `costWasserstein` for a symmetric cost function. -/
theorem costWasserstein_comm {c : X → X → ℝ} (hsymm : ∀ x y, c x y = c y x)
    (μ ν : Measure X) :
    costWasserstein c μ ν = costWasserstein c ν μ :=
  TauCeti.transportCost_comm (fun x y ↦ congrArg ENNReal.ofReal (hsymm x y)) μ ν

/-- Vanishing on the diagonal whenever `c x x = 0` for all `x`. -/
theorem costWasserstein_self {c : X → X → ℝ} (hdiag : ∀ x, c x x = 0) (μ : Measure X) :
    costWasserstein c μ μ = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  calc costWasserstein c μ μ
      ≤ ∫⁻ z, ENNReal.ofReal (c z.1 z.2) ∂μ.diagonalCoupling :=
        TauCeti.transportCost_le_lintegral μ.isCoupling_diagonalCoupling _
    _ ≤ ∫⁻ x, ENNReal.ofReal (c x x) ∂μ := by
        rw [← μ.measurePreserving_diagonal.map_eq]
        exact lintegral_map_le _ (measurable_id'.prodMk measurable_id').aemeasurable
    _ = 0 := by simp [hdiag]

/-- Scaling the cost by a positive real constant scales `costWasserstein` by `ENNReal.ofReal a`. -/
theorem costWasserstein_const_mul {c : X → X → ℝ} {a : ℝ} (ha : 0 < a) (μ ν : Measure X) :
    costWasserstein (fun x y ↦ a * c x y) μ ν = ENNReal.ofReal a * costWasserstein c μ ν := by
  rw [costWasserstein_def, costWasserstein_def]
  have heq : (fun z : X × X ↦ ENNReal.ofReal (a * c z.1 z.2)) =
      fun z : X × X ↦ ENNReal.ofReal a * ENNReal.ofReal (c z.1 z.2) :=
    funext fun z ↦ ENNReal.ofReal_mul ha.le
  rw [heq]
  exact TauCeti.transportCost_const_mul (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top

/-- Upper bound for `costWasserstein` by the cost integral against any coupling. -/
theorem costWasserstein_le_lintegral {c : X → X → ℝ} {μ ν : Measure X} {π : Measure (X × X)}
    (hπ : IsCoupling π μ ν) :
    costWasserstein c μ ν ≤ ∫⁻ z, ENNReal.ofReal (c z.1 z.2) ∂π :=
  TauCeti.transportCost_le_lintegral hπ _

/-- **Triangle inequality** for `costWasserstein` on a standard Borel space when `c` is a
nonnegative measurable function satisfying the triangle inequality. -/
theorem costWasserstein_triangle [StandardBorelSpace X] {c : X → X → ℝ}
    (hc : Measurable (Function.uncurry c)) (hc0 : ∀ x y, 0 ≤ c x y)
    (htri : ∀ x y z, c x z ≤ c x y + c y z)
    (μ ν ρ : Measure X) [IsFiniteMeasure ν] :
    costWasserstein c μ ρ ≤ costWasserstein c μ ν + costWasserstein c ν ρ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_
  have h1 : costWasserstein c μ ν < costWasserstein c μ ν + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right (ne_top_of_le_ne_top hlt.ne le_self_add)
      (ENNReal.half_pos (ENNReal.coe_ne_zero.mpr hε.ne')).ne'
  have h2 : costWasserstein c ν ρ < costWasserstein c ν ρ + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right (ne_top_of_le_ne_top hlt.ne le_add_self)
      (ENNReal.half_pos (ENNReal.coe_ne_zero.mpr hε.ne')).ne'
  obtain ⟨π₁, hπ₁, hπ₁lt⟩ := TauCeti.transportCost_lt_iff.mp h1
  obtain ⟨π₂, hπ₂, hπ₂lt⟩ := TauCeti.transportCost_lt_iff.mp h2
  have hfin₂ : IsFiniteMeasure π₂ := hπ₂.isFiniteMeasure
  have hmid : π₁.snd = π₂.fst := hπ₁.snd_eq.trans hπ₂.fst_eq.symm
  have hcm : Measurable (fun z : X × X ↦ ENNReal.ofReal (c z.1 z.2)) :=
    ENNReal.measurable_ofReal.comp hc
  obtain ⟨ζ, hζfst, hζsnd, hζle⟩ := Measure.exists_comp_lintegral_le_of_exists_glue
    (c := fun z : X × X ↦ ENNReal.ofReal (c z.1 z.2))
    (MeasureTheory.Measure.exists_glue_of_standardBorel_right π₁ π₂ hmid) hcm hcm fun x y z ↦ by
      rw [← ENNReal.ofReal_add (hc0 x y) (hc0 y z)]
      exact ENNReal.ofReal_le_ofReal (htri x y z)
  have hζ : IsCoupling ζ μ ρ := ⟨hζfst.trans hπ₁.fst_eq, hζsnd.trans hπ₂.snd_eq⟩
  calc costWasserstein c μ ρ
      ≤ ∫⁻ q, ENNReal.ofReal (c q.1 q.2) ∂ζ := costWasserstein_le_lintegral hζ
    _ ≤ (∫⁻ w, ENNReal.ofReal (c w.1 w.2) ∂π₁) + ∫⁻ v, ENNReal.ofReal (c v.1 v.2) ∂π₂ := hζle
    _ ≤ (costWasserstein c μ ν + (ε : ℝ≥0∞) / 2) + (costWasserstein c ν ρ + (ε : ℝ≥0∞) / 2) :=
        add_le_add hπ₁lt.le hπ₂lt.le
    _ = costWasserstein c μ ν + costWasserstein c ν ρ + ε := by
        rw [add_add_add_comm, ENNReal.add_halves]

/-- **Faithfulness of `costWasserstein`** on a Polish Borel space: for a nonnegative
lower-semicontinuous cost `c` that vanishes only on the diagonal, `costWasserstein c μ ν = 0` iff
`μ = ν` for probability measures `μ, ν`. -/
theorem costWasserstein_eq_zero_iff [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    {c : X → X → ℝ} (hdiag : ∀ x, c x x = 0)
    (hsep : ∀ x y, c x y = 0 → x = y) (hc0 : ∀ x y, 0 ≤ c x y)
    (hlsc : LowerSemicontinuous (fun z : X × X ↦ ENNReal.ofReal (c z.1 z.2)))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    costWasserstein c μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ costWasserstein_self hdiag μ⟩
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling μ ν hlsc
  have hlint0 : ∫⁻ z, ENNReal.ofReal (c z.1 z.2) ∂π = 0 := hπ.lintegral_eq.trans h0
  have hae0 : (fun z : X × X ↦ ENNReal.ofReal (c z.1 z.2)) =ᵐ[π] 0 :=
    (lintegral_eq_zero_iff hlsc.measurable).mp hlint0
  have hdiag_ae : (Prod.fst : X × X → X) =ᵐ[π] Prod.snd := by
    filter_upwards [hae0] with z hz
    have hcz : c z.1 z.2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hz
    exact hsep z.1 z.2 (le_antisymm hcz (hc0 z.1 z.2))
  rw [← hπ.fst_eq, ← hπ.snd_eq, Measure.fst, Measure.snd, Measure.map_congr hdiag_ae]

end CostWasserstein

section WeightedHolderCost

variable {X : Type*}

/-- **Weighted Hölder cost** for a bounded metric `d`, a Lyapunov function `V`, weight `β`, and
Hölder exponent `ε`:
`weightedHolderCost d V β ε x y = (d x y) ^ ε * (1 + β * V x + β * V y) ^ (1 - ε)`. -/
@[expose]
def weightedHolderCost (d : X → X → ℝ) (V : X → ℝ) (β ε : ℝ) (x y : X) : ℝ :=
  (d x y) ^ ε * (1 + β * V x + β * V y) ^ (1 - ε)

/-- Definitional unfolding of `ProbabilityTheory.weightedHolderCost`. -/
theorem weightedHolderCost_def (d : X → X → ℝ) (V : X → ℝ) (β ε : ℝ) :
    weightedHolderCost d V β ε =
      fun x y ↦ (d x y) ^ ε * (1 + β * V x + β * V y) ^ (1 - ε) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.weightedHolderCost`. -/
@[simp, grind =]
theorem weightedHolderCost_apply (d : X → X → ℝ) (V : X → ℝ) (β ε : ℝ) (x y : X) :
    weightedHolderCost d V β ε x y = (d x y) ^ ε * (1 + β * V x + β * V y) ^ (1 - ε) := rfl

/-- Nonnegativity of `weightedHolderCost` when `0 ≤ d`, `0 ≤ V`, and `0 ≤ β`. -/
theorem weightedHolderCost_nonneg {d : X → X → ℝ} {V : X → ℝ} {β ε : ℝ}
    (hd0 : ∀ x y, 0 ≤ d x y) (hV0 : ∀ x, 0 ≤ V x) (hβ : 0 ≤ β) (x y : X) :
    0 ≤ weightedHolderCost d V β ε x y := by
  rw [weightedHolderCost_apply]
  exact mul_nonneg (Real.rpow_nonneg (hd0 x y) ε)
    (Real.rpow_nonneg (by nlinarith [hV0 x, hV0 y]) (1 - ε))

/-- Vanishing of `weightedHolderCost` on the diagonal when `d x x = 0` and `ε ≠ 0`. -/
theorem weightedHolderCost_self {d : X → X → ℝ} {V : X → ℝ} {β ε : ℝ}
    (hdiag : ∀ x, d x x = 0) (hε : ε ≠ 0) (x : X) :
    weightedHolderCost d V β ε x x = 0 := by
  rw [weightedHolderCost_apply, hdiag x, Real.zero_rpow hε, zero_mul]

/-- Symmetry of `weightedHolderCost` for a symmetric distance `d`. -/
theorem weightedHolderCost_comm {d : X → X → ℝ} {V : X → ℝ} {β ε : ℝ}
    (hsymm : ∀ x y, d x y = d y x) (x y : X) :
    weightedHolderCost d V β ε x y = weightedHolderCost d V β ε y x := by
  rw [weightedHolderCost_apply, weightedHolderCost_apply, hsymm x y]
  ring_nf

/-- Lower bound `(d x y) ^ ε ≤ weightedHolderCost d V β ε x y` whenever `d ≥ 0`, `V ≥ 0`, `β ≥ 0`,
and `ε ≤ 1`. -/
theorem rpow_le_weightedHolderCost {d : X → X → ℝ} {V : X → ℝ} {β ε : ℝ}
    (hd0 : ∀ x y, 0 ≤ d x y) (hV0 : ∀ x, 0 ≤ V x) (hβ : 0 ≤ β) (hε1 : ε ≤ 1) (x y : X) :
    (d x y) ^ ε ≤ weightedHolderCost d V β ε x y := by
  rw [weightedHolderCost_apply]
  have hbase : 1 ≤ 1 + β * V x + β * V y := by nlinarith [hV0 x, hV0 y]
  have hrpow : 1 ≤ (1 + β * V x + β * V y) ^ (1 - ε) :=
    Real.one_le_rpow hbase (sub_nonneg.mpr hε1)
  nlinarith [Real.rpow_nonneg (hd0 x y) ε]

/-- Lower bound `d x y ≤ weightedHolderCost d V β ε x y` whenever `0 ≤ d ≤ 1`, `V ≥ 0`, `β ≥ 0`,
and `ε ∈ [0, 1]`. -/
theorem dist_le_weightedHolderCost {d : X → X → ℝ} {V : X → ℝ} {β ε : ℝ}
    (hd0 : ∀ x y, 0 ≤ d x y) (hd1 : ∀ x y, d x y ≤ 1) (hV0 : ∀ x, 0 ≤ V x) (hβ : 0 ≤ β)
    (hε1 : ε ≤ 1) (x y : X) :
    d x y ≤ weightedHolderCost d V β ε x y := by
  have h1 : d x y ≤ (d x y) ^ ε := by
    rcases eq_or_lt_of_le (hd0 x y) with h0 | hpos
    · rw [← h0]; exact Real.rpow_nonneg le_rfl ε
    · calc d x y = (d x y) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (d x y) ^ ε := Real.rpow_le_rpow_of_exponent_ge hpos (hd1 x y) hε1
  exact h1.trans (rpow_le_weightedHolderCost hd0 hV0 hβ hε1 x y)

end WeightedHolderCost

/-! ### 2. Duality-Based Lifting of Pointwise Kernel Transport Bounds -/

section KernelLift

/-- **Duality-based lifting of pointwise kernel transport bounds for lower-semicontinuous costs**:
on a Polish Borel space `X`, if `ENNReal.ofReal ∘ uncurry c` is lower semicontinuous for a real
cost `c : X → X → ℝ`, and a Markov kernel `κ` satisfies the pointwise contraction
`costWasserstein c (κ x) (κ y) ≤ ENNReal.ofReal ρ * ENNReal.ofReal (c x y)` (`ρ ≥ 0`), then for
all probability measures `μ, ν`,
`costWasserstein c (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ ENNReal.ofReal ρ * costWasserstein c μ ν`. -/
theorem costWasserstein_comp_le_mul_of_lowerSemicontinuous {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {c : X → X → ℝ}
    (hlsc : LowerSemicontinuous (fun z : X × X ↦ ENNReal.ofReal (c z.1 z.2)))
    {κ : Kernel X X} [IsMarkovKernel κ] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hpt : ∀ x y : X,
      costWasserstein c (κ x) (κ y) ≤ ENNReal.ofReal ρ * ENNReal.ofReal (c x y))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    costWasserstein c (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ ENNReal.ofReal ρ * costWasserstein c μ ν := by
  have hduality :=
    TauCeti.isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
      (μ := κ ∘ₘ μ) (ν := κ ∘ₘ ν) hlsc
  rw [costWasserstein_def]
  refine hduality.2 ?_
  rintro r ⟨φ, ψ, hfeas, rfl⟩
  have hφ_int : ∀ m : Measure X, [IsFiniteMeasure m] → Integrable φ m := fun m _ ↦ φ.integrable m
  have hψ_int : ∀ m : Measure X, [IsFiniteMeasure m] → Integrable ψ m := fun m _ ↦ ψ.integrable m
  have hcomp_φ : ∫ y, φ y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, φ y ∂κ x ∂μ := by
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (hφ_int _), Kernel.const_apply]
  have hcomp_ψ : ∫ y, ψ y ∂(κ ∘ₘ ν) = ∫ x, ∫ y, ψ y ∂κ x ∂ν := by
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (hψ_int _), Kernel.const_apply]
  let Φ : X → ℝ := fun x ↦ ∫ y, φ y ∂κ x
  let Ψ : X → ℝ := fun y ↦ ∫ z, ψ z ∂κ y
  have hΦ_int : Integrable Φ μ := by
    simpa only [Φ, Kernel.const_apply] using
      (hφ_int ((κ ∘ₖ Kernel.const Unit μ) ())).integral_comp
  have hΨ_int : Integrable Ψ ν := by
    simpa only [Ψ, Kernel.const_apply] using
      (hψ_int ((κ ∘ₖ Kernel.const Unit ν) ())).integral_comp
  have hval_eq : kantorovichDualValue (κ ∘ₘ μ) (κ ∘ₘ ν) φ ψ = kantorovichDualValue μ ν Φ Ψ := by
    rw [kantorovichDualValue_def, kantorovichDualValue_def, hcomp_φ, hcomp_ψ]
  rw [hval_eq]
  rcases eq_or_lt_of_le hρ with rfl | hρpos
  · have hπ0 : IsCoupling (μ.prod ν) μ ν := TauCeti.isCoupling_prod μ ν
    rw [kantorovichDualValue_eq_integral hπ0 hΦ_int hΨ_int]
    have hpt0 : ∀ z : X × X, ENNReal.ofReal (Φ z.1 + Ψ z.2) ≤ 0 := fun z ↦ by
      have hweak := hfeas.ofReal_kantorovichDualValue_le_transportCost
        (μ := κ z.1) (ν := κ z.2) (hφ_int (κ z.1)) (hψ_int (κ z.2))
      rw [kantorovichDualValue_def] at hweak
      simpa using hweak.trans (hpt z.1 z.2)
    have hle0 : ENNReal.ofReal (∫ z, (Φ z.1 + Ψ z.2) ∂(μ.prod ν)) ≤ 0 :=
      (TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
        (lintegral_mono hpt0)).trans_eq (by simp)
    exact hle0.trans zero_le
  · rw [← costWasserstein_const_mul hρpos μ ν, costWasserstein_def]
    refine le_transportCost fun π hπ ↦ ?_
    rw [kantorovichDualValue_eq_integral hπ hΦ_int hΨ_int]
    have hpt_dual : ∀ z : X × X,
        ENNReal.ofReal (Φ z.1 + Ψ z.2) ≤ ENNReal.ofReal (ρ * c z.1 z.2) := fun z ↦ by
      have hweak := hfeas.ofReal_kantorovichDualValue_le_transportCost
        (μ := κ z.1) (ν := κ z.2) (hφ_int (κ z.1)) (hψ_int (κ z.2))
      rw [kantorovichDualValue_def] at hweak
      rw [ENNReal.ofReal_mul hρpos.le]
      exact hweak.trans (hpt z.1 z.2)
    exact TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
      (lintegral_mono hpt_dual)

private lemma costWasserstein_comp_le_mul_of_weightedHolderCost_aux {X : Type*}
    {t t' : TopologicalSpace X} (ht'le : t' ≤ t)
    (ht_polish : @PolishSpace X t) (ht'_polish : @PolishSpace X t')
    [mX : MeasurableSpace X] [hb : @BorelSpace X t mX]
    {d : X → X → ℝ} (hd_cont : @Continuous (X × X) ℝ (@instTopologicalSpaceProd X X t t) _
      (Function.uncurry d))
    {V : X → ℝ} (hV_cont : @Continuous X ℝ t' _ V)
    {β ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {κ : Kernel X X} [IsMarkovKernel κ] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hpt : ∀ x y : X,
      costWasserstein (weightedHolderCost d V β ε) (κ x) (κ y) ≤
        ENNReal.ofReal ρ * ENNReal.ofReal (weightedHolderCost d V β ε x y))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    costWasserstein (weightedHolderCost d V β ε) (κ ∘ₘ μ) (κ ∘ₘ ν) ≤
      ENNReal.ofReal ρ * costWasserstein (weightedHolderCost d V β ε) μ ν := by
  have hborel' : @BorelSpace X t' mX :=
    ⟨hb.measurable_eq.trans
      (MeasureTheory.borel_eq_borel_of_le (t := t') (t' := t) ht'_polish ht_polish ht'le).symm⟩
  let _ : TopologicalSpace X := t'
  have hd_cont' : Continuous (Function.uncurry d) := by
    rw [continuous_def]
    intro s hs
    have ho : IsOpen[@instTopologicalSpaceProd X X t t] (Function.uncurry d ⁻¹' s) :=
      @Continuous.isOpen_preimage (X × X) ℝ (@instTopologicalSpaceProd X X t t) _
        (Function.uncurry d) hd_cont s hs
    rw [@isOpen_prod_iff X X t t] at ho
    rw [isOpen_prod_iff]
    intro x y hxy
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := ho x y hxy
    exact ⟨u, v, ht'le u hu, ht'le v hv, hxu, hyv, huv⟩
  have hV1 : Continuous (fun z : X × X ↦ V z.1) := hV_cont.comp continuous_fst
  have hV2 : Continuous (fun z : X × X ↦ V z.2) := hV_cont.comp continuous_snd
  have hcost_cont : Continuous (fun z : X × X ↦ weightedHolderCost d V β ε z.1 z.2) := by
    have h1 : Continuous (fun z : X × X ↦ (d z.1 z.2) ^ ε) :=
      hd_cont'.rpow_const fun _ ↦ Or.inr hε0
    have hbase : Continuous (fun z : X × X ↦ 1 + β * V z.1 + β * V z.2) :=
      (continuous_const.add (continuous_const.mul hV1)).add (continuous_const.mul hV2)
    exact h1.mul (hbase.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hε1))
  exact costWasserstein_comp_le_mul_of_lowerSemicontinuous
    (ENNReal.continuous_ofReal.comp hcost_cont).lowerSemicontinuous hρ hpt μ ν

/-- **Duality lifting for Borel-measurable weighted Hölder costs** (allowing merely Borel-measurable
Lyapunov functions `V` via Polish topology refinement): on a Polish Borel space `X`, if `d` is
jointly continuous and `V` is Borel measurable, then any pointwise contraction in
`costWasserstein (weightedHolderCost d V β ε)` lifts to all probability measures. -/
theorem costWasserstein_comp_le_mul_of_weightedHolderCost {X : Type*}
    [t : TopologicalSpace X] [ht_polish : PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {d : X → X → ℝ} (hd_cont : Continuous (Function.uncurry d))
    {V : X → ℝ} (hV : Measurable V)
    {β ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {κ : Kernel X X} [IsMarkovKernel κ] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hpt : ∀ x y : X,
      costWasserstein (weightedHolderCost d V β ε) (κ x) (κ y) ≤
        ENNReal.ofReal ρ * ENNReal.ofReal (weightedHolderCost d V β ε x y))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    costWasserstein (weightedHolderCost d V β ε) (κ ∘ₘ μ) (κ ∘ₘ ν) ≤
      ENNReal.ofReal ρ * costWasserstein (weightedHolderCost d V β ε) μ ν := by
  obtain ⟨t', ht'le, hV_cont, ht'_polish⟩ := hV.exists_continuous
  exact @costWasserstein_comp_le_mul_of_weightedHolderCost_aux X t t' ht'le ht_polish
    ht'_polish _ _ d hd_cont V hV_cont β ε hε0 hε1 κ _ ρ hρ hpt μ ν _ _

end KernelLift

/-! ### 3. Weak-Harris Contraction in the Weighted Hölder Cost -/

section WeakHarrisContraction

private lemma costWasserstein_le_one_of_le_one {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} (hd1 : ∀ x y, d x y ≤ 1)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    costWasserstein d μ ν ≤ 1 := by
  have hc_le : ∀ z : X × X, ENNReal.ofReal (d z.1 z.2) ≤ 1 := fun z ↦
    (ENNReal.ofReal_le_ofReal (hd1 z.1 z.2)).trans_eq ENNReal.ofReal_one
  exact (costWasserstein_le_lintegral (TauCeti.isCoupling_prod μ ν)).trans
    ((lintegral_mono hc_le).trans_eq (by simp))

private lemma costWasserstein_weightedHolderCost_le_rpow_mul {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} (hd_meas : Measurable (Function.uncurry d)) (hd0 : ∀ x y, 0 ≤ d x y)
    {V : X → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {β ε : ℝ} (hβ : 0 ≤ β) (hε0 : 0 < ε) (hε1 : ε < 1)
    {μ ν : Measure X} [IsProbabilityMeasure μ]
    (hVμ : Integrable V μ) (hVν : Integrable V ν) :
    costWasserstein (weightedHolderCost d V β ε) μ ν ≤
      (costWasserstein d μ ν) ^ ε *
        ENNReal.ofReal ((1 + β * ∫ u, V u ∂μ + β * ∫ v, V v ∂ν) ^ (1 - ε)) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hpq : (ε⁻¹).HolderConjugate ((1 - ε)⁻¹) := by
    rw [Real.holderConjugate_iff]
    exact ⟨(one_lt_inv₀ hε0).mpr hε1, by rw [inv_inv, inv_inv]; ring⟩
  have hint_Vμ_nn : 0 ≤ ∫ u, V u ∂μ := integral_nonneg fun u ↦ hV0 u
  have hint_Vν_nn : 0 ≤ ∫ v, V v ∂ν := integral_nonneg fun v ↦ hV0 v
  have hA_int : ∀ π : Measure (X × X), IsCoupling π μ ν →
      costWasserstein (weightedHolderCost d V β ε) μ ν ≤
        (∫⁻ z, ENNReal.ofReal (d z.1 z.2) ∂π) ^ ε *
          ENNReal.ofReal ((1 + β * ∫ u, V u ∂μ + β * ∫ v, V v ∂ν) ^ (1 - ε)) := fun π hπ ↦ by
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    let f : X × X → ℝ≥0∞ := fun z ↦ (ENNReal.ofReal (d z.1 z.2)) ^ ε
    let g : X × X → ℝ≥0∞ := fun z ↦ (ENNReal.ofReal (1 + β * V z.1 + β * V z.2)) ^ (1 - ε)
    have hf_meas : Measurable f := (ENNReal.measurable_ofReal.comp hd_meas).pow_const ε
    have hg_meas : Measurable g := (ENNReal.measurable_ofReal.comp
      ((measurable_const.add ((hV.comp measurable_fst).const_mul β)).add
        ((hV.comp measurable_snd).const_mul β))).pow_const (1 - ε)
    have hfg_eq : ∀ z : X × X,
        ENNReal.ofReal (weightedHolderCost d V β ε z.1 z.2) = (f * g) z := fun z ↦ by
      rw [weightedHolderCost_apply, Pi.mul_apply,
        ENNReal.ofReal_mul (Real.rpow_nonneg (hd0 z.1 z.2) ε),
        ← ENNReal.ofReal_rpow_of_nonneg (hd0 z.1 z.2) hε0.le,
        ← ENNReal.ofReal_rpow_of_nonneg (by nlinarith [hV0 z.1, hV0 z.2]) h1ε.le]
    have hfp : ∀ z : X × X, f z ^ ε⁻¹ = ENNReal.ofReal (d z.1 z.2) := fun z ↦ by
      dsimp only [f]; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hε0.ne', ENNReal.rpow_one]
    have hgq : ∀ z : X × X, g z ^ (1 - ε)⁻¹ = ENNReal.ofReal (1 + β * V z.1 + β * V z.2) :=
      fun z ↦ by dsimp only [g]; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ h1ε.ne', ENNReal.rpow_one]
    have hV1_int : Integrable (fun z : X × X ↦ V z.1) π := hπ.integrable_comp_fst hVμ
    have hV2_int : Integrable (fun z : X × X ↦ V z.2) π := hπ.integrable_comp_snd hVν
    have h12 : Integrable (fun z : X × X ↦ 1 + β * V z.1) π :=
      (integrable_const 1).add (hV1_int.const_mul β)
    have hbase_int : Integrable (fun z : X × X ↦ 1 + β * V z.1 + β * V z.2) π :=
      h12.add (hV2_int.const_mul β)
    have hbase_nn : ∀ z : X × X, 0 ≤ 1 + β * V z.1 + β * V z.2 := fun z ↦ by
      nlinarith [hV0 z.1, hV0 z.2]
    have hlint_base : ∫⁻ z, ENNReal.ofReal (1 + β * V z.1 + β * V z.2) ∂π =
        ENNReal.ofReal (1 + β * ∫ u, V u ∂μ + β * ∫ v, V v ∂ν) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hbase_int (ae_of_all _ hbase_nn)]
      congr 1
      rw [integral_add h12 (hV2_int.const_mul β),
        integral_add (integrable_const 1) (hV1_int.const_mul β),
        integral_const, integral_const_mul, integral_const_mul,
        smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
        hπ.integral_comp_fst hV.aestronglyMeasurable,
        hπ.integral_comp_snd hV.aestronglyMeasurable]
    calc costWasserstein (weightedHolderCost d V β ε) μ ν
        ≤ ∫⁻ z, (f * g) z ∂π := (costWasserstein_le_lintegral hπ).trans_eq (lintegral_congr hfg_eq)
      _ ≤ (∫⁻ z, f z ^ ε⁻¹ ∂π) ^ (1 / ε⁻¹) * (∫⁻ z, g z ^ (1 - ε)⁻¹ ∂π) ^ (1 / (1 - ε)⁻¹) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq π hpq hf_meas.aemeasurable hg_meas.aemeasurable
      _ = (∫⁻ z, ENNReal.ofReal (d z.1 z.2) ∂π) ^ ε *
            ENNReal.ofReal ((1 + β * ∫ u, V u ∂μ + β * ∫ v, V v ∂ν) ^ (1 - ε)) := by
          simp_rw [hfp, hgq, one_div, inv_inv, hlint_base]
          rw [ENNReal.ofReal_rpow_of_nonneg (by nlinarith) h1ε.le]
  set B : ℝ≥0∞ := ENNReal.ofReal ((1 + β * ∫ u, V u ∂μ + β * ∫ v, V v ∂ν) ^ (1 - ε))
  have hBpos : 0 < B := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by nlinarith) _)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hlt ↦ ?_
  have hW_ne_top : costWasserstein d μ ν ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.top_rpow_of_pos hε0, ENNReal.top_mul hBpos.ne'] at hlt
    exact (lt_irrefl ⊤) hlt
  have htend : Tendsto (fun n : ℕ ↦ (costWasserstein d μ ν + ((n : ℝ≥0∞) + 1)⁻¹) ^ ε * B) atTop
      (𝓝 ((costWasserstein d μ ν) ^ ε * B)) := by
    have harg : Tendsto (fun n : ℕ ↦ costWasserstein d μ ν + ((n : ℝ≥0∞) + 1)⁻¹) atTop
        (𝓝 (costWasserstein d μ ν + 0)) := by
      refine tendsto_const_nhds.add ?_
      have hreal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      refine hreal.congr fun n ↦ ?_
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg n)
        zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [add_zero] at harg
    exact ENNReal.Tendsto.mul_const ((ENNReal.continuous_rpow_const.tendsto _).comp harg)
      (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds
    (ENNReal.lt_add_right hlt.ne (ENNReal.coe_ne_zero.mpr hδ.ne')))).exists
  have hlt_n : costWasserstein d μ ν < costWasserstein d μ ν + ((n : ℝ≥0∞) + 1)⁻¹ :=
    ENNReal.lt_add_right hW_ne_top (ENNReal.inv_ne_zero.mpr
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩))
  obtain ⟨π, hπ, hπlt⟩ := TauCeti.transportCost_lt_iff.mp hlt_n
  exact (hA_int π hπ).trans ((mul_le_mul_left (ENNReal.rpow_le_rpow hπlt.le hε0.le) B).trans hn.le)

/-- **Pointwise Hairer–Mattingly–Scheutzow contraction** in `weightedHolderCost d V β ε`:
under Lyapunov drift `∫ V ∂(κ x) ≤ γV * V x + KV` (`V ≥ 1`, `γV ∈ [0, 1)`, `KV ≥ 0`), local
`d`-contraction on `{d < 1}` with rate `θ ∈ (0, 1)`, and a `d`-small sublevel set `{V ≤ R}`
(`R > 2 * KV / (1 - γV)`, contraction `1 - δ` with `δ > 0`), for every `ε ∈ (0, 1)` there
exist `β > 0` and `ρ ∈ (0, 1)` such that for all `x, y : X`,
`costWasserstein (weightedHolderCost d V β ε) (κ x) (κ y) ≤
  ENNReal.ofReal ρ * ENNReal.ofReal (weightedHolderCost d V β ε x y)`. -/
theorem costWasserstein_weightedHolderCost_contraction_pointwise {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} (hd_meas : Measurable (Function.uncurry d))
    (hd0 : ∀ x y, 0 ≤ d x y) (hd1 : ∀ x y, d x y ≤ 1)
    {κ : Kernel X X} [IsMarkovKernel κ]
    {V : X → ℝ} (hV : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    {γV KV θ R δ ε : ℝ}
    (hγ0 : 0 ≤ γV) (hγ1 : γV < 1) (hK0 : 0 ≤ KV)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γV * V x + KV)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hloc : ∀ x y, d x y < 1 → costWasserstein d (κ x) (κ y) ≤ ENNReal.ofReal (θ * d x y))
    (hR : 2 * KV / (1 - γV) < R) (hδ0 : 0 < δ)
    (hsmall : ∀ x y, V x ≤ R → V y ≤ R → costWasserstein d (κ x) (κ y) ≤ ENNReal.ofReal (1 - δ))
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ β > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ x y : X,
      costWasserstein (weightedHolderCost d V β ε) (κ x) (κ y) ≤
        ENNReal.ofReal ρ * ENNReal.ofReal (weightedHolderCost d V β ε x y) := by
  have hV0 : ∀ x, 0 ≤ V x := fun x ↦ zero_le_one.trans (hV1 x)
  have h1γ : 0 < 1 - γV := sub_pos.mpr hγ1
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hRpos : 0 < R := lt_of_le_of_lt (div_nonneg (by linarith) h1γ.le) hR
  set α : ℝ := max θ (1 - δ)
  have hα0 : 0 < α := lt_of_lt_of_le hθ0 (le_max_left _ _)
  have hα1 : α < 1 := max_lt hθ1 (by linarith)
  have hα_inv_gt1 : 1 < α ^ (-ε / (1 - ε)) := by
    rw [neg_div, Real.rpow_neg hα0.le]
    exact one_lt_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hα0 _,
      Real.rpow_lt_one hα0.le hα1 (div_pos hε0 h1ε)⟩
  set M : ℝ := α ^ (-ε / (1 - ε)) - 1
  have hMpos : 0 < M := sub_pos.mpr hα_inv_gt1
  set β : ℝ := M / (4 * (KV + 1))
  have hβpos : 0 < β := div_pos hMpos (by linarith)
  have h2βK : 2 * β * KV ≤ M / 2 := by
    have hK1 : 0 < KV + 1 := by linarith
    have heq : 2 * β * KV = (M / 2) * (KV / (KV + 1)) := by dsimp [β]; field_simp [hK1.ne']; ring
    rw [heq]; nlinarith [(div_le_one hK1).mpr (by linarith : KV ≤ KV + 1)]
  have hρ1_lt1 : α ^ ε * (1 + 2 * β * KV) ^ (1 - ε) < 1 := by
    have h1 : (1 + 2 * β * KV) ^ (1 - ε) < (α ^ (-ε / (1 - ε))) ^ (1 - ε) :=
      Real.rpow_lt_rpow (by nlinarith) (by dsimp [M] at h2βK; linarith) h1ε
    rw [← Real.rpow_mul hα0.le, div_mul_cancel₀ _ h1ε.ne'] at h1
    have h3 : α ^ ε * α ^ (-ε) = 1 := by rw [← Real.rpow_add hα0, add_neg_cancel, Real.rpow_zero]
    nlinarith [Real.rpow_pos_of_pos hα0 ε]
  set γbar : ℝ := γV + 2 * KV / R
  have hγbar0 : 0 ≤ γbar := add_nonneg hγ0 (div_nonneg (by linarith) hRpos.le)
  have hγbar1 : γbar < 1 := by
    have hdiv : 2 * KV / R < 1 - γV :=
      (div_lt_iff₀ hRpos).mpr (by linarith [(div_lt_iff₀ h1γ).mp hR])
    linarith
  set ρ₁ : ℝ := α ^ ε * (1 + 2 * β * KV) ^ (1 - ε)
  set ρ₂ : ℝ := ((1 + β * γbar * R) / (1 + β * R)) ^ (1 - ε)
  have hρ1_pos : 0 < ρ₁ :=
    mul_pos (Real.rpow_pos_of_pos hα0 ε) (Real.rpow_pos_of_pos (by nlinarith) (1 - ε))
  have hfrac_pos : 0 < (1 + β * γbar * R) / (1 + β * R) :=
    div_pos (by nlinarith [mul_nonneg (mul_nonneg hβpos.le hγbar0) hRpos.le]) (by nlinarith)
  have hfrac_lt1 : (1 + β * γbar * R) / (1 + β * R) < 1 :=
    (div_lt_one (by nlinarith)).mpr (by nlinarith [mul_pos hβpos hRpos])
  set ρ : ℝ := max ρ₁ ρ₂
  have hρ_mem : ρ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hρ1_pos (le_max_left _ _),
    max_lt hρ1_lt1 (Real.rpow_lt_one hfrac_pos.le hfrac_lt1 h1ε)⟩
  refine ⟨β, hβpos, ρ, hρ_mem, fun x y ↦ ?_⟩
  have hholder := costWasserstein_weightedHolderCost_le_rpow_mul hd_meas hd0 hV hV0 hβpos.le hε0 hε1
    (hdrift x).1 (hdrift y).1
  have hV_sum : 1 + β * ∫ u, V u ∂κ x + β * ∫ v, V v ∂κ y ≤
      1 + β * γV * (V x + V y) + 2 * β * KV := by nlinarith [(hdrift x).2, (hdrift y).2]
  have hV_sum_nn : 0 ≤ 1 + β * ∫ u, V u ∂κ x + β * ∫ v, V v ∂κ y := by
    have hx0 : 0 ≤ ∫ u, V u ∂κ x := integral_nonneg fun u ↦ hV0 u
    have hy0 : 0 ≤ ∫ v, V v ∂κ y := integral_nonneg fun v ↦ hV0 v
    nlinarith
  have hW_xy_nn : 0 ≤ 1 + β * V x + β * V y := by nlinarith [hV0 x, hV0 y]
  have hratio_small : 1 + β * γV * (V x + V y) + 2 * β * KV ≤
      (1 + 2 * β * KV) * (1 + β * V x + β * V y) := by
    have hβS : 0 ≤ β * (V x + V y) := mul_nonneg hβpos.le (add_nonneg (hV0 x) (hV0 y))
    have h1 : γV * (β * (V x + V y)) ≤ β * (V x + V y) := by nlinarith
    have h2 : 0 ≤ (2 * β * KV) * (β * (V x + V y)) := mul_nonneg (by nlinarith) hβS
    nlinarith
  have hcase_small : costWasserstein d (κ x) (κ y) ≤ ENNReal.ofReal (α * d x y) →
      costWasserstein (weightedHolderCost d V β ε) (κ x) (κ y) ≤
        ENNReal.ofReal ρ * ENNReal.ofReal (weightedHolderCost d V β ε x y) := fun hW_d ↦ by
    have h1 : (costWasserstein d (κ x) (κ y)) ^ ε ≤ ENNReal.ofReal ((α * d x y) ^ ε) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hα0.le (hd0 x y)) hε0.le]
      exact ENNReal.rpow_le_rpow hW_d hε0.le
    have h2 : (1 + β * ∫ u, V u ∂κ x + β * ∫ v, V v ∂κ y) ^ (1 - ε) ≤
        ((1 + 2 * β * KV) * (1 + β * V x + β * V y)) ^ (1 - ε) :=
      Real.rpow_le_rpow hV_sum_nn (hV_sum.trans hratio_small) h1ε.le
    have hstep1 := hholder.trans (mul_le_mul' h1 (ENNReal.ofReal_le_ofReal h2))
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hα0.le (hd0 x y)) ε),
      Real.mul_rpow hα0.le (hd0 x y), Real.mul_rpow (by nlinarith) hW_xy_nn] at hstep1
    have hr1_eq : α ^ ε * d x y ^ ε * ((1 + 2 * β * KV) ^ (1 - ε) *
        (1 + β * V x + β * V y) ^ (1 - ε)) = ρ₁ * weightedHolderCost d V β ε x y := by
      rw [weightedHolderCost_apply]; dsimp [ρ₁]; ring
    rw [hr1_eq] at hstep1
    exact hstep1.trans ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ρ₁ ρ₂)
      (weightedHolderCost_nonneg hd0 hV0 hβpos.le x y))).trans_eq (ENNReal.ofReal_mul hρ_mem.1.le))
  by_cases hd_lt : d x y < 1
  · exact hcase_small <| (hloc x y hd_lt).trans <|
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left θ (1 - δ)) (hd0 x y))
  · have hd_eq : d x y = 1 := le_antisymm (hd1 x y) (not_lt.mp hd_lt)
    by_cases hC : V x ≤ R ∧ V y ≤ R
    · exact hcase_small <| by
        rw [hd_eq, mul_one]
        exact (hsmall x y hC.1 hC.2).trans (ENNReal.ofReal_le_ofReal (le_max_right θ (1 - δ)))
    · have hSge : R ≤ V x + V y := by
        rcases not_and_or.mp hC with hx | hy <;> linarith [hV0 x, hV0 y]
      have h1 : (costWasserstein d (κ x) (κ y)) ^ ε ≤ 1 :=
        (ENNReal.rpow_le_rpow (costWasserstein_le_one_of_le_one hd1 (κ x) (κ y)) hε0.le).trans_eq
          (ENNReal.one_rpow ε)
      have hγS : γV * (V x + V y) + 2 * KV ≤ γbar * (V x + V y) := by
        have h2K_le : 2 * KV ≤ (2 * KV / R) * (V x + V y) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hRpos]
          exact mul_le_mul_of_nonneg_left hSge (by linarith)
        dsimp only [γbar]; linarith
      have hden : 0 < 1 + β * R := add_pos_of_pos_of_nonneg zero_lt_one (mul_pos hβpos hRpos).le
      have hratio_large : 1 + β * γbar * (V x + V y) ≤
          ((1 + β * γbar * R) / (1 + β * R)) * (1 + β * V x + β * V y) := by
        have hdiff_ge : 0 ≤ β * (1 - γbar) * (V x + V y - R) :=
          mul_nonneg (mul_nonneg hβpos.le (by linarith)) (by linarith)
        have hident : (1 + β * γbar * R) * (1 + β * V x + β * V y) -
            (1 + β * γbar * (V x + V y)) * (1 + β * R) = β * (1 - γbar) * (V x + V y - R) := by
          ring
        exact (le_div_iff₀ hden).mpr (by linarith) |>.trans_eq (div_mul_eq_mul_div _ _ _).symm
      have hV_sum_bar : 1 + β * ∫ u, V u ∂κ x + β * ∫ v, V v ∂κ y ≤ 1 + β * γbar * (V x + V y) :=
        by linarith [mul_le_mul_of_nonneg_left hγS hβpos.le]
      have h2 : (1 + β * ∫ u, V u ∂κ x + β * ∫ v, V v ∂κ y) ^ (1 - ε) ≤
          (((1 + β * γbar * R) / (1 + β * R)) * (1 + β * V x + β * V y)) ^ (1 - ε) :=
        Real.rpow_le_rpow hV_sum_nn (hV_sum_bar.trans hratio_large) h1ε.le
      have hstep1 : costWasserstein (weightedHolderCost d V β ε) (κ x) (κ y) ≤
          ENNReal.ofReal
            ((((1 + β * γbar * R) / (1 + β * R)) * (1 + β * V x + β * V y)) ^ (1 - ε)) := by
        have hmul := mul_le_mul' h1 (ENNReal.ofReal_le_ofReal h2)
        rw [one_mul] at hmul
        exact hholder.trans hmul
      have hr2_eq :
          (((1 + β * γbar * R) / (1 + β * R)) * (1 + β * V x + β * V y)) ^ (1 - ε) =
          ρ₂ * weightedHolderCost d V β ε x y := by
        rw [Real.mul_rpow hfrac_pos.le hW_xy_nn, weightedHolderCost_apply, hd_eq,
          Real.one_rpow, one_mul]
      rw [hr2_eq] at hstep1
      exact hstep1.trans ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ρ₁ ρ₂)
        (weightedHolderCost_nonneg hd0 hV0 hβpos.le x y))).trans_eq
          (ENNReal.ofReal_mul hρ_mem.1.le))

/-- **Measure-level weak-Harris contraction** in `costWasserstein (weightedHolderCost d V β ε)`:
on a Polish Borel space `X`, under drift, local `d`-contraction, and `d`-small sublevel set, for
every `ε ∈ (0, 1)` there exist `β > 0` and `ρ ∈ (0, 1)` such that
`costWasserstein (weightedHolderCost d V β ε) (κ ∘ₘ μ) (κ ∘ₘ ν) ≤
  ENNReal.ofReal ρ * costWasserstein (weightedHolderCost d V β ε) μ ν`
for all probability measures `μ, ν`. -/
theorem costWasserstein_weightedHolderCost_comp_contraction {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {d : X → X → ℝ} (hd_cont : Continuous (Function.uncurry d))
    (hd0 : ∀ x y, 0 ≤ d x y) (hd1 : ∀ x y, d x y ≤ 1)
    {κ : Kernel X X} [IsMarkovKernel κ]
    {V : X → ℝ} (hV : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    {γV KV θ R δ ε : ℝ}
    (hγ0 : 0 ≤ γV) (hγ1 : γV < 1) (hK0 : 0 ≤ KV)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γV * V x + KV)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hloc : ∀ x y, d x y < 1 → costWasserstein d (κ x) (κ y) ≤ ENNReal.ofReal (θ * d x y))
    (hR : 2 * KV / (1 - γV) < R) (hδ0 : 0 < δ)
    (hsmall : ∀ x y, V x ≤ R → V y ≤ R → costWasserstein d (κ x) (κ y) ≤ ENNReal.ofReal (1 - δ))
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ β > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        costWasserstein (weightedHolderCost d V β ε) (κ ∘ₘ μ) (κ ∘ₘ ν) ≤
          ENNReal.ofReal ρ * costWasserstein (weightedHolderCost d V β ε) μ ν := by
  obtain ⟨β, hβ, ρ, hρ, hpt⟩ :=
    costWasserstein_weightedHolderCost_contraction_pointwise hd_cont.measurable hd0 hd1 hV hV1
      hγ0 hγ1 hK0 hdrift hθ0 hθ1 hloc hR hδ0 hsmall hε0 hε1
  exact ⟨β, hβ, ρ, hρ, fun μ ν _ _ ↦
    costWasserstein_comp_le_mul_of_weightedHolderCost hd_cont hV hε0.le hε1.le hρ.1.le hpt μ ν⟩

/-- **Iterated `n`-step contraction** in `costWasserstein`: if a Markov kernel `κ` contracts
`costWasserstein c` by a factor `ρ ≥ 0` in one step on all probability measures, then `κ ^ n`
contracts `costWasserstein c` by `ρ ^ n`. -/
theorem costWasserstein_weightedHolderCost_pow_comp_contraction {X : Type*} [MeasurableSpace X]
    {c : X → X → ℝ} {κ : Kernel X X} [IsMarkovKernel κ] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      costWasserstein c (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ ENNReal.ofReal ρ * costWasserstein c μ ν)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    costWasserstein c ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ ν) ≤
      ENNReal.ofReal (ρ ^ n) * costWasserstein c μ ν := by
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Measure.id_comp, Measure.id_comp, pow_zero,
      ENNReal.ofReal_one, one_mul]
  | succ n ih =>
    have hcomp : ∀ m : Measure X,
        (κ ^ (n + 1) : Kernel X X) ∘ₘ m = κ ∘ₘ ((κ ^ n : Kernel X X) ∘ₘ m) := fun m ↦ by
      have h : (κ ^ (n + 1) : Kernel X X) = κ ∘ₖ (κ ^ n) := pow_succ' κ n
      rw [h, ← Measure.comp_assoc]
    rw [hcomp μ, hcomp ν, pow_succ', ENNReal.ofReal_mul hρ, mul_assoc]
    exact (hstep _ _).trans (mul_le_mul_right ih _)

/-- **Global `1`-Lipschitzness of `κ` in `costWasserstein d`**: under local `d`-contraction on
`{d < 1}` with `θ ≤ 1` and `d ≤ 1`, `costWasserstein d (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ costWasserstein d μ ν`
for all probability measures `μ, ν`. -/
theorem costWasserstein_comp_le_of_local_contraction {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {d : X → X → ℝ} (hd_cont : Continuous (Function.uncurry d))
    (hd0 : ∀ x y, 0 ≤ d x y) (hd1 : ∀ x y, d x y ≤ 1)
    {κ : Kernel X X} [IsMarkovKernel κ] {θ : ℝ} (hθ1 : θ ≤ 1)
    (hloc : ∀ x y, d x y < 1 → costWasserstein d (κ x) (κ y) ≤ ENNReal.ofReal (θ * d x y))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    costWasserstein d (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ costWasserstein d μ ν := by
  have hpt : ∀ x y : X,
      costWasserstein d (κ x) (κ y) ≤ ENNReal.ofReal 1 * ENNReal.ofReal (d x y) := fun x y ↦ by
    rw [ENNReal.ofReal_one, one_mul]
    by_cases hlt : d x y < 1
    · exact (hloc x y hlt).trans (ENNReal.ofReal_le_ofReal (by nlinarith [hd0 x y]))
    · rw [le_antisymm (hd1 x y) (not_lt.mp hlt), ENNReal.ofReal_one]
      exact costWasserstein_le_one_of_le_one hd1 (κ x) (κ y)
  simpa only [ENNReal.ofReal_one, one_mul] using
    costWasserstein_comp_le_mul_of_lowerSemicontinuous
      (ENNReal.continuous_ofReal.comp hd_cont).lowerSemicontinuous zero_le_one hpt μ ν

end WeakHarrisContraction

/-! ### 4. Discrete-Time Weak-Harris Existence, Uniqueness, and Geometric Convergence -/

section DiscreteWeakHarris

private lemma exists_limit_of_summable_costWasserstein {X : Type*}
    [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {d : X → X → ℝ} (hd_cont : Continuous (Function.uncurry d))
    (hd0 : ∀ x y, 0 ≤ d x y) (hdiag : ∀ x, d x x = 0)
    (hdtri : ∀ x y z, d x z ≤ d x y + d y z)
    {c₀ : ℝ} (hdom : ∀ x y, min (dist x y) 1 ≤ c₀ * d x y)
    {μ : ℕ → Measure X} [∀ n, IsProbabilityMeasure (μ n)]
    {b : ℕ → ℝ} (hb0 : ∀ n, 0 < b n) (hbsum : Summable b)
    (hstep : ∀ n, costWasserstein d (μ n) (μ (n + 1)) < ENNReal.ofReal (b n)) :
    ∃ π : Measure X, IsProbabilityMeasure π ∧
      ∀ n, costWasserstein d (μ n) π ≤ ENNReal.ofReal (∑' k, b (n + k)) := by
  have : Nonempty X := Measure.nonempty_of_neZero (μ 0)
  choose q hq hqlt using fun n ↦ TauCeti.transportCost_lt_iff.mp (hstep n)
  have : ∀ n, IsProbabilityMeasure (q n) := fun n ↦ (hq n).isProbabilityMeasure
  set P : Measure (ℕ → X) := TauCeti.Measure.chainMeasure (X := fun _ ↦ X) q
  have hev : ∀ n, Measurable fun x : ℕ → X ↦ x n := fun n ↦ measurable_pi_apply n
  have hadj : ∀ n, P.map (fun x ↦ (x n, x (n + 1))) = q n :=
    TauCeti.Measure.map_adjacent_chainMeasure_of_isCoupling hq
  have hdm : Measurable (fun z : X × X ↦ ENNReal.ofReal (d z.1 z.2)) :=
    ENNReal.measurable_ofReal.comp hd_cont.measurable
  have hjump : ∀ n, ∫⁻ x, ENNReal.ofReal (d (x n) (x (n + 1))) ∂P ≤ ENNReal.ofReal (b n) :=
    fun n ↦ by
      have hqn := hqlt n
      rw [← hadj n] at hqn
      exact (lintegral_map hdm ((hev n).prodMk (hev (n + 1))) (μ := P)).symm.trans_le hqn.le
  have hmeas_adj : ∀ n, Measurable fun x : ℕ → X ↦ ENNReal.ofReal (d (x n) (x (n + 1))) :=
    fun n ↦ hdm.comp ((hev n).prodMk (hev (n + 1)))
  have htsum_lint : ∫⁻ x, (∑' n, ENNReal.ofReal (d (x n) (x (n + 1)))) ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun n ↦ (hmeas_adj n).aemeasurable]
    exact ne_top_of_le_ne_top (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hb0 n).le) hbsum]; exact ENNReal.ofReal_ne_top)
      (tsum_le_tsum hjump)
  have hae_cauchy : ∀ᵐ x ∂P, CauchySeq fun n ↦ x n := by
    filter_upwards [(ae_lt_top (Measurable.tsum hmeas_adj) htsum_lint).mono fun _ h ↦ h.ne]
      with x hx
    have hsum_d : Summable (fun n ↦ d (x n) (x (n + 1))) :=
      (NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hx)).congr fun n ↦
        ENNReal.toReal_ofReal (hd0 _ _)
    have hsum_min : Summable (fun n ↦ min (dist (x n) (x (n + 1))) 1) :=
      Summable.of_nonneg_of_le (fun n ↦ le_min dist_nonneg zero_le_one)
        (fun n ↦ hdom (x n) (x (n + 1))) (hsum_d.mul_left c₀)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum_min.tendsto_atTop_zero) (1 / 2) (by norm_num)
    have hdist_eq : ∀ n ≥ N,
        dist (x n) (x (n + 1)) = min (dist (x n) (x (n + 1))) 1 := fun n hn ↦ by
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min dist_nonneg zero_le_one)] at hlt
      have hdlt1 : dist (x n) (x (n + 1)) < 1 := by
        by_contra hge
        have : min (dist (x n) (x (n + 1))) 1 = 1 := min_eq_right (not_lt.mp hge)
        linarith
      exact (min_eq_left hdlt1.le).symm
    refine cauchySeq_of_summable_dist ?_
    rw [← summable_nat_add_iff N] at hsum_min ⊢
    exact hsum_min.congr fun k ↦ (hdist_eq (k + N) (Nat.le_add_left N k)).symm
  obtain ⟨Z, hZ, hZtend, hcoup⟩ :=
    TauCeti.Measure.exists_measurable_isCoupling_map_chainMeasure hq hae_cauchy
  refine ⟨P.map Z, (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance,
    fun n ↦ ?_⟩
  have hle_tail : ∀ᵐ x ∂P,
      ENNReal.ofReal (d (x n) (Z x)) ≤ ∑' k, ENNReal.ofReal (d (x (n + k)) (x (n + k + 1))) := by
    filter_upwards [hZtend] with x hZx
    have hshift : Tendsto (fun m ↦ x (n + m)) atTop (𝓝 (Z x)) := by
      simpa only [Function.comp_def, add_comm] using hZx.comp (tendsto_add_atTop_nat n)
    have hlim : Tendsto (fun m ↦ ENNReal.ofReal (d (x n) (x (n + m)))) atTop
        (𝓝 (ENNReal.ofReal (d (x n) (Z x)))) :=
      (ENNReal.continuous_ofReal.comp hd_cont).continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hshift)
    refine le_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
    have htri_m : ∀ k, ENNReal.ofReal (d (x n) (x (n + k))) ≤
        ∑ i ∈ Finset.range k, ENNReal.ofReal (d (x (n + i)) (x (n + i + 1))) := fun k ↦ by
      induction k with
      | zero => simp [hdiag]
      | succ k ihk =>
        rw [Finset.sum_range_succ, ← add_assoc]
        exact ((ENNReal.ofReal_le_ofReal (hdtri _ _ _)).trans_eq
          (ENNReal.ofReal_add (hd0 _ _) (hd0 _ _))).trans (add_le_add_left ihk _)
    exact (htri_m m).trans (sum_le_tsum (Finset.range m))
  calc costWasserstein d (μ n) (P.map Z)
      ≤ ∫⁻ z, ENNReal.ofReal (d z.1 z.2) ∂(P.map fun x ↦ (x n, Z x)) :=
        costWasserstein_le_lintegral (hcoup n)
    _ = ∫⁻ x, ENNReal.ofReal (d (x n) (Z x)) ∂P := lintegral_map hdm ((hev n).prodMk hZ)
    _ ≤ ∫⁻ x, (∑' k, ENNReal.ofReal (d (x (n + k)) (x (n + k + 1)))) ∂P :=
        lintegral_mono_ae hle_tail
    _ = ∑' k, ∫⁻ x, ENNReal.ofReal (d (x (n + k)) (x (n + k + 1))) ∂P :=
        lintegral_tsum fun k ↦ (hmeas_adj (n + k)).aemeasurable
    _ ≤ ∑' k, ENNReal.ofReal (b (n + k)) := tsum_le_tsum fun k ↦ hjump (n + k)
    _ = ENNReal.ofReal (∑' k, b (n + k)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hb0 (n + k)).le)
          (hbsum.comp_injective (add_right_injective n))).symm

private lemma costWasserstein_weightedHolderCost_dirac_le {X : Type*} [MeasurableSpace X]
    {d : X → X → ℝ} (hd_meas : Measurable (Function.uncurry d))
    (hd0 : ∀ x y, 0 ≤ d x y) (hd1 : ∀ x y, d x y ≤ 1)
    {V : X → ℝ} (hV : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    {β ε : ℝ} (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : X) {ν : Measure X} [IsProbabilityMeasure ν] (hVν : Integrable V ν) :
    costWasserstein (weightedHolderCost d V β ε) (Measure.dirac x) ν ≤
      ENNReal.ofReal ((1 + β * V x + β * ∫ y, V y ∂ν) ^ (1 - ε)) := by
  have hholder := costWasserstein_weightedHolderCost_le_rpow_mul (μ := Measure.dirac x) hd_meas
    hd0 hV (fun z ↦ zero_le_one.trans (hV1 z)) hβ.le hε0 hε1
    (integrable_dirac' hV.stronglyMeasurable (by simp)) hVν
  have h1 : (costWasserstein d (Measure.dirac x) ν) ^ ε ≤ 1 :=
    (ENNReal.rpow_le_rpow (costWasserstein_le_one_of_le_one hd1 _ _) hε0.le).trans_eq
      (ENNReal.one_rpow ε)
  rw [integral_dirac' V x hV.stronglyMeasurable] at hholder
  exact hholder.trans (by simpa only [one_mul] using mul_le_mul_left h1 _)

/-- **Discrete-Time Weak-Harris Wasserstein Geometric Ergodicity Theorem
(Hairer–Mattingly–Scheutzow 2011 / Butkovsky 2014)**:
let `X` be a nonempty complete separable Borel metric space and `d` a bounded continuous metric on
`X` dominating the truncated ambient metric (`min (dist x y) 1 ≤ c₀ * d x y`). Let `κ` be a Markov
kernel on `X` satisfying:
1. Geometric Lyapunov drift `∫ V ∂(κ x) ≤ γV * V x + KV` (`V ≥ 1`, `γV ∈ [0, 1)`, `KV ≥ 0`),
2. Local `d`-contraction `costWasserstein d (κ x) (κ y) ≤ ENNReal.ofReal (θ * d x y)` when
   `d x y < 1` (`θ ∈ (0, 1)`),
3. `d`-small sublevel set `{V ≤ R}` (`R > 2 * KV / (1 - γV)`, `δ > 0`).

Then:
* `κ` admits a **unique** invariant probability measure `π`,
* `Integrable V π` and `∫ x, V x ∂π ≤ KV / (1 - γV)`,
* for every `ε ∈ (0, 1)`, there exist `C > 0` and `ρ ∈ (0, 1)` such that for all `n : ℕ` and
  `x : X`, both `(costWasserstein d ((κ ^ n) x) π).toReal ≤ C * ρ ^ n * (V x) ^ (1 - ε)` and
  `(costWasserstein (fun u v ↦ (d u v) ^ ε) ((κ ^ n) x) π).toReal ≤ C * ρ ^ n * (V x) ^ (1 - ε)`. -/
theorem existsUnique_invariant_geometric_ergodic_of_weak_harris {X : Type*}
    [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {d : X → X → ℝ} (hd_cont : Continuous (Function.uncurry d))
    (hd0 : ∀ x y, 0 ≤ d x y) (hd1 : ∀ x y, d x y ≤ 1)
    (hdiag : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (hdtri : ∀ x y z, d x z ≤ d x y + d y z) (hsep : ∀ x y, d x y = 0 → x = y)
    {c₀ : ℝ} (hdom : ∀ x y, min (dist x y) 1 ≤ c₀ * d x y)
    {κ : Kernel X X} [IsMarkovKernel κ]
    {V : X → ℝ} (hV : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    {γV KV θ R δ : ℝ}
    (hγ0 : 0 ≤ γV) (hγ1 : γV < 1) (hK0 : 0 ≤ KV)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γV * V x + KV)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hloc : ∀ x y, d x y < 1 → costWasserstein d (κ x) (κ y) ≤ ENNReal.ofReal (θ * d x y))
    (hR : 2 * KV / (1 - γV) < R) (hδ0 : 0 < δ)
    (hsmall : ∀ x y, V x ≤ R → V y ≤ R → costWasserstein d (κ x) (κ y) ≤ ENNReal.ofReal (1 - δ)) :
    ∃ π : Measure X,
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure X, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      Integrable V π ∧ ∫ x, V x ∂π ≤ KV / (1 - γV) ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (n : ℕ) (x : X),
        (costWasserstein d ((κ ^ n) x) π).toReal ≤ C * ρ ^ n * (V x) ^ (1 - ε) ∧
        (costWasserstein (fun u v ↦ (d u v) ^ ε) ((κ ^ n) x) π).toReal ≤
          C * ρ ^ n * (V x) ^ (1 - ε) := by
  have hV0 : ∀ x, 0 ≤ V x := fun x ↦ zero_le_one.trans (hV1 x)
  have h1γ : 0 < 1 - γV := sub_pos.mpr hγ1
  -- Step 1: Existence of an invariant law via `ε = 1/2` contraction and chain gluing
  obtain ⟨βhalf, hβhalf, ρhalf, ⟨hρh0, hρh1⟩, hcontr_half⟩ :=
    costWasserstein_weightedHolderCost_comp_contraction hd_cont hd0 hd1 hV hV1 hγ0 hγ1 hK0
      hdrift hθ0 hθ1 hloc hR hδ0 hsmall (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let μ : ℕ → Measure X := fun n ↦ (κ ^ n) x₀
  have hbase_x0_pos : 0 < 1 + βhalf * V x₀ + βhalf * (γV * V x₀ + KV) := by
    have h1 : 0 ≤ γV * V x₀ + KV := add_nonneg (mul_nonneg hγ0 (hV0 x₀)) hK0
    nlinarith [hV0 x₀]
  set A₀ : ℝ := (1 + βhalf * V x₀ + βhalf * (γV * V x₀ + KV)) ^ (1 - (1 / 2 : ℝ)) + 1
  have hpos1 : 0 < (1 + βhalf * V x₀ + βhalf * (γV * V x₀ + KV)) ^ (1 - (1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos hbase_x0_pos _
  have hA₀ : 0 < A₀ := by dsimp only [A₀]; linarith
  have hstep_b : ∀ n : ℕ, costWasserstein d (μ n) (μ (n + 1)) < ENNReal.ofReal (A₀ * ρhalf ^ n) :=
    fun n ↦ by
      have hpow := costWasserstein_weightedHolderCost_pow_comp_contraction hρh0.le hcontr_half
        (Measure.dirac x₀) (κ x₀) n
      have h1 : (κ ^ n : Kernel X X) ∘ₘ Measure.dirac x₀ = μ n :=
        Measure.dirac_bind (κ ^ n).measurable x₀
      have h2 : (κ ^ n : Kernel X X) ∘ₘ (κ x₀) = μ (n + 1) := by
        change ((κ ^ n : Kernel X X) * κ) x₀ = (κ ^ (n + 1)) x₀; rw [← pow_succ]
      rw [h1, h2] at hpow
      have hinit := costWasserstein_weightedHolderCost_dirac_le hd_cont.measurable hd0 hd1 hV hV1
        hβhalf (ε := 1 / 2) (by norm_num) (by norm_num) x₀ (hdrift x₀).1
      have hmono := costWasserstein_mono
        (dist_le_weightedHolderCost hd0 hd1 hV0 hβhalf.le (ε := 1 / 2) (by norm_num))
        (μ n) (μ (n + 1))
      have hint_kx0_nn : 0 ≤ ∫ y, V y ∂κ x₀ := integral_nonneg fun y ↦ hV0 y
      have hbase_le : (1 + βhalf * V x₀ + βhalf * ∫ y, V y ∂κ x₀) ^ (1 - (1 / 2 : ℝ)) ≤
          (1 + βhalf * V x₀ + βhalf * (γV * V x₀ + KV)) ^ (1 - (1 / 2 : ℝ)) :=
        Real.rpow_le_rpow (by nlinarith [hV0 x₀]) (by nlinarith [(hdrift x₀).2]) (by norm_num)
      have hbound_le : costWasserstein d (μ n) (μ (n + 1)) ≤
          ENNReal.ofReal ((1 + βhalf * V x₀ + βhalf * (γV * V x₀ + KV)) ^ (1 - (1 / 2 : ℝ)) *
            ρhalf ^ n) := by
        rw [mul_comm, ENNReal.ofReal_mul (pow_nonneg hρh0.le n)]
        exact hmono.trans (hpow.trans (mul_le_mul_right
          (hinit.trans (ENNReal.ofReal_le_ofReal hbase_le)) _))
      exact hbound_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hA₀ (pow_pos hρh0 n))).mpr
        (by dsimp only [A₀]; nlinarith [pow_pos hρh0 n]))
  have hbsum : Summable (fun n : ℕ ↦ A₀ * ρhalf ^ n) :=
    (summable_geometric_of_lt_one hρh0.le hρh1).mul_left A₀
  obtain ⟨π, hπ_prob, hπ_tail⟩ := exists_limit_of_summable_costWasserstein hd_cont hd0 hdiag hdtri
    hdom (fun n ↦ mul_pos hA₀ (pow_pos hρh0 n)) hbsum hstep_b
  have hπ_tend : Tendsto (fun n ↦ costWasserstein d (μ n) π) atTop (𝓝 0) := by
    have htail_zero :
        Tendsto (fun n ↦ ENNReal.ofReal (∑' k, A₀ * ρhalf ^ (n + k))) atTop (𝓝 0) := by
      have heq : ∀ n : ℕ, ∑' k, A₀ * ρhalf ^ (n + k) = (A₀ / (1 - ρhalf)) * ρhalf ^ n := fun n ↦ by
        have h1 : (fun k : ℕ ↦ A₀ * ρhalf ^ (n + k)) = fun k ↦ (A₀ * ρhalf ^ n) * ρhalf ^ k :=
          funext fun k ↦ by rw [pow_add]; ring
        rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hρh0.le hρh1]; ring
      simp_rw [heq]
      have hreal : Tendsto (fun n : ℕ ↦ (A₀ / (1 - ρhalf)) * ρhalf ^ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hρh0.le hρh1).const_mul (A₀ / (1 - ρhalf))
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_zero
      (fun _ ↦ zero_le) hπ_tail
  -- Step 2: `π` is `κ`-invariant via global `1`-Lipschitzness of `κ` in `costWasserstein d`
  have hπ_inv : κ.Invariant π := by
    have h0 : costWasserstein d (κ ∘ₘ π) π = 0 := by
      have ht : Tendsto (fun n ↦ costWasserstein d (κ ∘ₘ π) (μ (n + 1)) +
          costWasserstein d (μ (n + 1)) π) atTop (𝓝 (0 + 0)) := by
        refine Tendsto.add ?_ (hπ_tend.comp (tendsto_add_atTop_nat 1))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hπ_tend
          (fun _ ↦ zero_le) fun n ↦ ?_
        have hsucc : μ (n + 1) = κ ∘ₘ μ n := by
          change (κ ^ (n + 1)) x₀ = κ ∘ₘ (κ ^ n) x₀
          rw [pow_succ']; exact Kernel.comp_apply κ (κ ^ n) x₀
        rw [hsucc, costWasserstein_comm hsymm (κ ∘ₘ π)]
        exact costWasserstein_comp_le_of_local_contraction hd_cont hd0 hd1 hθ1.le hloc (μ n) π
      rw [add_zero] at ht
      exact nonpos_iff_eq_zero.mp (ge_of_tendsto ht (Eventually.of_forall fun n ↦
        costWasserstein_triangle hd_cont.measurable hd0 hdtri _ _ _))
    exact (costWasserstein_eq_zero_iff hdiag hsep hd0
      (ENNReal.continuous_ofReal.comp hd_cont).lowerSemicontinuous (κ ∘ₘ π) π).mp h0
  -- Step 3: Finite `V`-moment of `π` and uniqueness of the invariant probability measure
  obtain ⟨hVπ, hVπ_le⟩ :=
    integrable_and_integral_le_of_drift_invariant hV hV0 hγ1 hK0 hdrift hπ_inv
  have hπ_uniq : ∀ π' : Measure X, IsProbabilityMeasure π' → κ.Invariant π' → π' = π := by
    intro π' hπ'_prob hπ'_inv
    obtain ⟨hVπ', -⟩ :=
      integrable_and_integral_le_of_drift_invariant hV hV0 hγ1 hK0 hdrift hπ'_inv
    have hfin : costWasserstein (weightedHolderCost d V βhalf (1 / 2)) π' π ≠ ⊤ := by
      have h1 := costWasserstein_weightedHolderCost_le_rpow_mul hd_cont.measurable hd0 hV hV0
        hβhalf.le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hVπ' hVπ
      have hpow1 : (costWasserstein d π' π) ^ (1 / 2 : ℝ) ≤ 1 :=
        (ENNReal.rpow_le_rpow (costWasserstein_le_one_of_le_one hd1 π' π) (by norm_num)).trans_eq
          (ENNReal.one_rpow (1 / 2 : ℝ))
      have hle_ofReal : costWasserstein (weightedHolderCost d V βhalf (1 / 2)) π' π ≤
          ENNReal.ofReal ((1 + βhalf * ∫ u, V u ∂π' + βhalf * ∫ v, V v ∂π) ^ (1 - (1 / 2 : ℝ))) :=
        h1.trans (by simpa only [one_mul] using mul_le_mul_left hpow1 _)
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_ofReal
    have hstep := hcontr_half π' π
    rw [hπ'_inv.def, hπ_inv.def] at hstep
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hstep
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρh0.le] at htr
    have hto0 : (costWasserstein (weightedHolderCost d V βhalf (1 / 2)) π' π).toReal = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith : (1 - ρhalf) *
        (costWasserstein (weightedHolderCost d V βhalf (1 / 2)) π' π).toReal ≤ 0)
        (sub_pos.mpr hρh1)) ENNReal.toReal_nonneg
    have hW0 : costWasserstein (weightedHolderCost d V βhalf (1 / 2)) π' π = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hto0 |>.resolve_right hfin
    exact (costWasserstein_eq_zero_iff hdiag hsep hd0
      (ENNReal.continuous_ofReal.comp hd_cont).lowerSemicontinuous π' π).mp <|
        nonpos_iff_eq_zero.mp <|
          (costWasserstein_mono (dist_le_weightedHolderCost hd0 hd1 hV0 hβhalf.le (by norm_num))
            π' π).trans_eq hW0
  -- Step 4: Geometric convergence for every `ε ∈ (0, 1)`
  refine ⟨π, hπ_prob, hπ_inv, hπ_uniq, hVπ, hVπ_le, fun ε ⟨hε0, hε1⟩ ↦ ?_⟩
  obtain ⟨β, hβ, ρ, hρ, hcontr⟩ :=
    costWasserstein_weightedHolderCost_comp_contraction hd_cont hd0 hd1 hV hV1 hγ0 hγ1 hK0
      hdrift hθ0 hθ1 hloc hR hδ0 hsmall hε0 hε1
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  set C : ℝ := (1 + β + β * (KV / (1 - γV))) ^ (1 - ε)
  have hCpos : 0 < C := Real.rpow_pos_of_pos (by nlinarith [div_nonneg hK0 h1γ.le]) (1 - ε)
  refine ⟨C, hCpos, ρ, hρ, fun n x ↦ ?_⟩
  have hpow := costWasserstein_weightedHolderCost_pow_comp_contraction hρ.1.le hcontr
    (Measure.dirac x) π n
  rw [Measure.dirac_bind (κ ^ n).measurable x, hπ_inv.pow_comp n] at hpow
  have hinit := costWasserstein_weightedHolderCost_dirac_le hd_cont.measurable hd0 hd1 hV hV1
    hβ hε0 hε1 x hVπ
  have hbase_le : 1 + β * V x + β * ∫ y, V y ∂π ≤ (1 + β + β * (KV / (1 - γV))) * V x := by
    nlinarith [hV1 x, mul_nonneg hβ.le (div_nonneg hK0 h1γ.le)]
  have hint_Vπ_nn : 0 ≤ ∫ y, V y ∂π := integral_nonneg fun y ↦ hV0 y
  have hrpow_le : (1 + β * V x + β * ∫ y, V y ∂π) ^ (1 - ε) ≤ C * (V x) ^ (1 - ε) :=
    (Real.rpow_le_rpow (by nlinarith [hV0 x]) hbase_le h1ε.le).trans_eq
      (Real.mul_rpow (by nlinarith [div_nonneg hK0 h1γ.le]) (hV0 x))
  have hmain_enn : costWasserstein (weightedHolderCost d V β ε) ((κ ^ n) x) π ≤
      ENNReal.ofReal (C * ρ ^ n * (V x) ^ (1 - ε)) := by
    have heq : ENNReal.ofReal (ρ ^ n) * ENNReal.ofReal (C * (V x) ^ (1 - ε)) =
        ENNReal.ofReal (C * ρ ^ n * (V x) ^ (1 - ε)) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg hρ.1.le n)]; exact congrArg ENNReal.ofReal (by ring)
    exact (hpow.trans
      (mul_le_mul_right (hinit.trans (ENNReal.ofReal_le_ofReal hrpow_le)) _)).trans_eq heq
  have hrhs_nn : 0 ≤ C * ρ ^ n * (V x) ^ (1 - ε) :=
    mul_nonneg (mul_nonneg hCpos.le (pow_nonneg hρ.1.le n)) (Real.rpow_nonneg (hV0 x) _)
  have htoReal : ∀ {c' : X → X → ℝ}, (∀ u v, c' u v ≤ weightedHolderCost d V β ε u v) →
      (costWasserstein c' ((κ ^ n) x) π).toReal ≤ C * ρ ^ n * (V x) ^ (1 - ε) := fun hle ↦
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((costWasserstein_mono hle ((κ ^ n) x) π).trans hmain_enn)).trans_eq
      (ENNReal.toReal_ofReal hrhs_nn)
  exact ⟨htoReal (dist_le_weightedHolderCost hd0 hd1 hV0 hβ.le hε1.le),
    htoReal (rpow_le_weightedHolderCost hd0 hV0 hβ.le hε1.le)⟩

end DiscreteWeakHarris

/-! ### 5. Continuous-Time Markov Semigroup Lifting -/

section SemigroupWeakHarris

/-- **Continuous-Time Weak-Harris Wasserstein Exponential Ergodicity Theorem**:
let `P : ℝ → Kernel X X` be a continuous-time Markov semigroup (`IsMarkovSemigroup P`) on a
nonempty complete separable Borel metric space `X` with bounded continuous metric `d` dominating
`min (dist x y) 1 ≤ c₀ * d x y`. Suppose that at some skeleton time `t₀ > 0`:
1. `P t₀` satisfies geometric Lyapunov drift `∫ V ∂(P t₀ x) ≤ γV * V x + KV` (`V ≥ 1`,
   `γV ∈ [0, 1)`, `KV ≥ 0`),
2. `P t₀` satisfies local `d`-contraction on `{d < 1}` with rate `θ ∈ (0, 1)`,
3. `P t₀` satisfies `d`-smallness on `{V ≤ R}` with `R > 2 * KV / (1 - γV)` and `δ > 0`,
4. Short-time uniform `costWasserstein d`-Lipschitz bound: there exists `L > 0` such that
   `costWasserstein d (P t x) (P t y) ≤ ENNReal.ofReal (L * d x y)` for all `t ∈ [0, t₀]` and
   `x, y : X`.

Then `P` admits a **unique** semigroup-invariant probability measure `π` (with `Integrable V π`
and `∫ x, V x ∂π ≤ KV / (1 - γV)`), and for every `ε ∈ (0, 1)` there exist `C > 0` and `ξ > 0`
such that for all `t ≥ 0` and `x : X`,
`(costWasserstein d (P t x) π).toReal ≤ C * Real.exp (-ξ * t) * (V x) ^ (1 - ε)`. -/
theorem existsUnique_invariant_exponential_ergodic_of_semigroup_weak_harris {X : Type*}
    [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {d : X → X → ℝ} (hd_cont : Continuous (Function.uncurry d))
    (hd0 : ∀ x y, 0 ≤ d x y) (hd1 : ∀ x y, d x y ≤ 1)
    (hdiag : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (hdtri : ∀ x y z, d x z ≤ d x y + d y z) (hsep : ∀ x y, d x y = 0 → x = y)
    {c₀ : ℝ} (hdom : ∀ x y, min (dist x y) 1 ≤ c₀ * d x y)
    {P : ℝ → Kernel X X} (hP : IsMarkovSemigroup P)
    {V : X → ℝ} (hV : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    {t₀ γV KV θ R δ L : ℝ} (ht₀ : 0 < t₀)
    (hγ0 : 0 ≤ γV) (hγ1 : γV < 1) (hK0 : 0 ≤ KV)
    (hdrift : ∀ x, Integrable V (P t₀ x) ∧ ∫ y, V y ∂(P t₀ x) ≤ γV * V x + KV)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hloc : ∀ x y, d x y < 1 → costWasserstein d (P t₀ x) (P t₀ y) ≤ ENNReal.ofReal (θ * d x y))
    (hR : 2 * KV / (1 - γV) < R) (hδ0 : 0 < δ)
    (hsmall : ∀ x y, V x ≤ R → V y ≤ R →
      costWasserstein d (P t₀ x) (P t₀ y) ≤ ENNReal.ofReal (1 - δ))
    (hL : 0 < L)
    (hshort : ∀ t ∈ Icc (0 : ℝ) t₀, ∀ x y : X,
      costWasserstein d (P t x) (P t y) ≤ ENNReal.ofReal (L * d x y)) :
    ∃ π : Measure X,
      (IsProbabilityMeasure π ∧ ∀ t ≥ 0, (P t).Invariant π) ∧
      (∀ π' : Measure X, IsProbabilityMeasure π' → (∀ t ≥ 0, (P t).Invariant π') → π' = π) ∧
      Integrable V π ∧ ∫ x, V x ∂π ≤ KV / (1 - γV) ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∃ ξ > 0, ∀ t ≥ 0, ∀ x : X,
        (costWasserstein d (P t x) π).toReal ≤ C * Real.exp (-ξ * t) * (V x) ^ (1 - ε) := by
  have : IsMarkovKernel (P t₀) := hP.isMarkovKernel ht₀.le
  obtain ⟨π, hπ_prob, hπ_t₀, hπ_uniq_t₀, hVπ, hVπ_le, hgeom⟩ :=
    existsUnique_invariant_geometric_ergodic_of_weak_harris hd_cont hd0 hd1 hdiag hsymm hdtri hsep
      hdom hV hV1 hγ0 hγ1 hK0 hdrift hθ0 hθ1 hloc hR hδ0 hsmall
  have hπ_all : ∀ t ≥ 0, (P t).Invariant π := fun t ht ↦ by
    have : IsMarkovKernel (P t) := hP.isMarkovKernel ht
    exact hπ_uniq_t₀ ((P t) ∘ₘ π) inferInstance (by
      rw [Kernel.Invariant, Measure.comp_assoc, ← hP.add_eq_comp ht ht₀.le, add_comm,
        hP.add_eq_comp ht₀.le ht, ← Measure.comp_assoc, hπ_t₀.def])
  refine ⟨π, ⟨hπ_prob, hπ_all⟩, fun π' h1 h2 ↦ hπ_uniq_t₀ π' h1 (h2 t₀ ht₀.le),
    hVπ, hVπ_le, fun ε hε ↦ ?_⟩
  obtain ⟨C₀, hC₀, ρ, ⟨hρ0, hρ1⟩, hdecay⟩ := hgeom ε hε
  set ξ : ℝ := -Real.log ρ / t₀
  have hξ : 0 < ξ := div_pos (neg_pos.mpr (Real.log_neg hρ0 hρ1)) ht₀
  set C : ℝ := L * C₀ * ρ⁻¹
  refine ⟨C, mul_pos (mul_pos hL hC₀) (inv_pos.mpr hρ0), ξ, hξ, fun t ht x ↦ ?_⟩
  set n : ℕ := Nat.floor (t / t₀)
  set s : ℝ := t - n * t₀
  have hn_le : (n : ℝ) * t₀ ≤ t := (le_div_iff₀ ht₀).mp (Nat.floor_le (div_nonneg ht ht₀.le))
  have ht_lt : t < ((n : ℝ) + 1) * t₀ := (div_lt_iff₀ ht₀).mp (Nat.lt_floor_add_one (t / t₀))
  have hs0 : 0 ≤ s := sub_nonneg.mpr hn_le
  have hs_le : s ≤ t₀ := by dsimp [s]; linarith
  have : IsMarkovKernel (P s) := hP.isMarkovKernel hs0
  have hPt_eq : P t x = (P s) ∘ₘ (((P t₀) ^ n) x) := by
    rw [show t = (n : ℝ) * t₀ + s by dsimp [s]; ring,
      hP.comp_apply (mul_nonneg (Nat.cast_nonneg n) ht₀.le) hs0, hP.mul_nat_eq_pow ht₀.le n]
  have hlift_s : costWasserstein d (P t x) π ≤
      ENNReal.ofReal L * costWasserstein d (((P t₀) ^ n) x) π := by
    calc costWasserstein d (P t x) π
        = costWasserstein d ((P s) ∘ₘ (((P t₀) ^ n) x)) ((P s) ∘ₘ π) := by
          rw [hPt_eq, (hπ_all s hs0).def]
      _ ≤ ENNReal.ofReal L * costWasserstein d (((P t₀) ^ n) x) π := by
          refine costWasserstein_comp_le_mul_of_lowerSemicontinuous (κ := P s)
            (ENNReal.continuous_ofReal.comp hd_cont).lowerSemicontinuous hL.le (fun u v ↦ ?_)
            (((P t₀) ^ n) x) π
          rw [← ENNReal.ofReal_mul hL.le]; exact hshort s ⟨hs0, hs_le⟩ u v
  have hW_ne_top : costWasserstein d (((P t₀) ^ n) x) π ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (costWasserstein_le_one_of_le_one hd1 _ _)
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW_ne_top) hlift_s
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le] at htr
  have hrn_le : ρ ^ n ≤ ρ⁻¹ * Real.exp (-ξ * t) := by
    have hrn_exp : ρ ^ n = Real.exp (-ξ * ((n : ℝ) * t₀)) := by
      rw [← Real.rpow_natCast ρ n, Real.rpow_def_of_pos hρ0]
      congr 1; dsimp only [ξ]; field_simp [ht₀.ne']
    have hinv_exp : ρ⁻¹ = Real.exp (ξ * t₀) := by
      rw [← Real.exp_log hρ0, ← Real.exp_neg]
      congr 1; dsimp only [ξ]; field_simp [ht₀.ne']
    rw [hrn_exp, hinv_exp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hV_rpow_nn : 0 ≤ (V x) ^ (1 - ε) := Real.rpow_nonneg (zero_le_one.trans (hV1 x)) _
  calc (costWasserstein d (P t x) π).toReal
      ≤ L * (costWasserstein d (((P t₀) ^ n) x) π).toReal := htr
    _ ≤ L * (C₀ * ρ ^ n * (V x) ^ (1 - ε)) := mul_le_mul_of_nonneg_left (hdecay n x).1 hL.le
    _ = L * C₀ * (V x) ^ (1 - ε) * ρ ^ n := by ring
    _ ≤ L * C₀ * (V x) ^ (1 - ε) * (ρ⁻¹ * Real.exp (-ξ * t)) :=
        mul_le_mul_of_nonneg_left hrn_le (by positivity)
    _ = C * Real.exp (-ξ * t) * (V x) ^ (1 - ε) := by dsimp only [C]; ring

end SemigroupWeakHarris

/-! ### 6. Nontrivial Positive and Negative Witnesses on `ℝ` -/

section Witnesses

private lemma costWasserstein_resetSemigroup_le (x y t : ℝ) :
    costWasserstein (fun u v : ℝ ↦ min (dist u v) 1)
      (resetSemigroup (Measure.dirac (0 : ℝ)) t x)
      (resetSemigroup (Measure.dirac (0 : ℝ)) t y) ≤
    ENNReal.ofReal (Real.exp (-t) * min (dist x y) 1) := by
  let a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-t))
  let b : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-t))
  let π : Measure (ℝ × ℝ) := a • Measure.dirac (x, y) + b • Measure.dirac (0, 0)
  have hπ : IsCoupling π
      (resetSemigroup (Measure.dirac (0 : ℝ)) t x)
      (resetSemigroup (Measure.dirac (0 : ℝ)) t y) := by
    simpa only [π, a, b, resetSemigroup_apply] using
      ((TauCeti.isCoupling_dirac_dirac x y).smul a).add
        ((TauCeti.isCoupling_dirac_dirac (0 : ℝ) (0 : ℝ)).smul b)
  calc costWasserstein (fun u v : ℝ ↦ min (dist u v) 1)
        (resetSemigroup (Measure.dirac (0 : ℝ)) t x)
        (resetSemigroup (Measure.dirac (0 : ℝ)) t y)
      ≤ ∫⁻ z, ENNReal.ofReal (min (dist z.1 z.2) 1) ∂π := costWasserstein_le_lintegral hπ
    _ = ENNReal.ofReal (Real.exp (-t) * min (dist x y) 1) := by
        simp [π, a, dist_self, lintegral_add_measure, lintegral_smul_measure,
          ENNReal.ofReal_mul (Real.exp_pos (-t)).le]

/-- **Nontrivial positive witness on `ℝ`**: the rate-`1` continuous-time reset semigroup toward
`Measure.dirac 0` on `ℝ`, with bounded metric `d x y = min (dist x y) 1` and nonconstant Lyapunov
function `V x = 1 + |x|`, satisfies all hypotheses and conclusions of
`existsUnique_invariant_exponential_ergodic_of_semigroup_weak_harris`. -/
theorem exists_semigroup_weak_harris_exponential_ergodic_real :
    ∃ (P : ℝ → Kernel ℝ ℝ) (d : ℝ → ℝ → ℝ) (V : ℝ → ℝ) (π : Measure ℝ),
      IsMarkovSemigroup P ∧
      Continuous (Function.uncurry d) ∧ (∀ x y, 0 ≤ d x y ∧ d x y ≤ 1) ∧
      Measurable V ∧ (∀ x, 1 ≤ V x) ∧ V 0 ≠ V 1 ∧
      IsProbabilityMeasure π ∧ (∀ t ≥ 0, (P t).Invariant π) ∧
      (∀ π' : Measure ℝ, IsProbabilityMeasure π' → (∀ t ≥ 0, (P t).Invariant π') → π' = π) ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∃ ξ > 0, ∀ t ≥ 0, ∀ x : ℝ,
        (costWasserstein d (P t x) π).toReal ≤ C * Real.exp (-ξ * t) * (V x) ^ (1 - ε) := by
  let P : ℝ → Kernel ℝ ℝ := resetSemigroup (Measure.dirac (0 : ℝ))
  let d : ℝ → ℝ → ℝ := fun x y ↦ min (dist x y) 1
  let V : ℝ → ℝ := fun x ↦ 1 + |x|
  have hP : IsMarkovSemigroup P := isMarkovSemigroup_resetSemigroup (Measure.dirac 0)
  have hd_cont : Continuous (Function.uncurry d) := continuous_dist.min continuous_const
  have hd0 : ∀ x y, 0 ≤ d x y := fun _ _ ↦ le_min dist_nonneg zero_le_one
  have hd1 : ∀ x y, d x y ≤ 1 := fun _ _ ↦ min_le_right _ _
  have hdtri : ∀ x y z, d x z ≤ d x y + d y z := fun x y z ↦ by
    dsimp only [d]
    rcases le_total (dist x y) 1 with hxy | hxy
    · rcases le_total (dist y z) 1 with hyz | hyz
      · rw [min_eq_left hxy, min_eq_left hyz]
        exact (min_le_left _ _).trans (dist_triangle x y z)
      · rw [min_eq_right hyz]
        linarith [min_le_right (dist x z) 1, le_min dist_nonneg zero_le_one (a := dist x y)]
    · rw [min_eq_right hxy]
      linarith [min_le_right (dist x z) 1, le_min dist_nonneg zero_le_one (a := dist y z)]
  have hsep : ∀ x y, d x y = 0 → x = y := fun x y h0 ↦ by
    dsimp only [d] at h0
    refine dist_le_zero.mp ?_
    by_contra hgt
    have : 0 < min (dist x y) 1 := lt_min (not_le.mp hgt) zero_lt_one
    linarith
  have hV : Measurable V := measurable_const.add continuous_abs.measurable
  have hV1 : ∀ x, 1 ≤ V x := fun x ↦ by dsimp [V]; linarith [abs_nonneg x]
  have hγ0 : 0 ≤ Real.exp (-1 : ℝ) := (Real.exp_pos _).le
  have hγ1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hdrift : ∀ x : ℝ,
      Integrable V (P 1 x) ∧ ∫ y, V y ∂(P 1 x) ≤ Real.exp (-1 : ℝ) * V x + 1 := fun x ↦ by
    have hdir1 : Integrable V (ENNReal.ofReal (Real.exp (-1 : ℝ)) • Measure.dirac x) :=
      (integrable_dirac' hV.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hdir2 : Integrable V (ENNReal.ofReal (1 - Real.exp (-1 : ℝ)) • Measure.dirac 0) :=
      (integrable_dirac' hV.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hP1 : P 1 x = ENNReal.ofReal (Real.exp (-1 : ℝ)) • Measure.dirac x +
        ENNReal.ofReal (1 - Real.exp (-1 : ℝ)) • Measure.dirac 0 := resetSemigroup_apply _ 1 x
    refine ⟨hP1 ▸ hdir1.add_measure hdir2, ?_⟩
    rw [hP1, integral_add_measure hdir1 hdir2, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hγ0, ENNReal.toReal_ofReal (sub_nonneg.mpr hγ1.le), smul_eq_mul,
      smul_eq_mul, integral_dirac' V x hV.stronglyMeasurable,
      integral_dirac' V 0 hV.stronglyMeasurable]
    simp only [V, abs_zero, add_zero, mul_one]; linarith [Real.exp_pos (-1 : ℝ)]
  have hR : 2 * (1 : ℝ) / (1 - Real.exp (-1 : ℝ)) < 4 := by
    have hexp : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    rw [div_lt_iff₀ (sub_pos.mpr hγ1)]; linarith
  have hsmall : ∀ x y, V x ≤ 4 → V y ≤ 4 →
      costWasserstein d (P 1 x) (P 1 y) ≤ ENNReal.ofReal (1 - (1 - Real.exp (-1 : ℝ))) := by
    intro x y _ _; rw [sub_sub_cancel]
    exact (costWasserstein_resetSemigroup_le x y 1).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith [hd1 x y, Real.exp_pos (-1 : ℝ)]))
  have hshort : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ,
      costWasserstein d (P t x) (P t y) ≤ ENNReal.ofReal (1 * d x y) := fun t ht x y ↦ by
    rw [one_mul]
    exact (costWasserstein_resetSemigroup_le x y t).trans
      (ENNReal.ofReal_le_ofReal (by
        have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
        nlinarith [hd0 x y]))
  obtain ⟨π, ⟨hπ_prob, hπ_all⟩, hπ_uniq, -, -, hconv⟩ :=
    existsUnique_invariant_exponential_ergodic_of_semigroup_weak_harris (c₀ := 1) hd_cont hd0 hd1
      (fun x ↦ by simp [d]) (fun x y ↦ by simp [d, dist_comm]) hdtri hsep
      (fun _ _ ↦ by simp [d]) hP hV hV1 zero_lt_one hγ0 hγ1 zero_le_one hdrift
      (Real.exp_pos _) hγ1 (fun x y _ ↦ costWasserstein_resetSemigroup_le x y 1) hR
      (sub_pos.mpr hγ1) hsmall zero_lt_one hshort
  exact ⟨P, d, V, π, hP, hd_cont, fun x y ↦ ⟨hd0 x y, hd1 x y⟩, hV, hV1, by norm_num [V],
    hπ_prob, hπ_all, hπ_uniq, hconv⟩

/-- **Nontrivial negative witness on `ℝ` (sharpness of `d`-contraction / `d`-smallness)**:
`Kernel.id` on `ℝ` is a Markov kernel satisfying trivial Lyapunov drift for `V ≡ 1` and global
`1`-Lipschitzness in `costWasserstein d`, yet fails uniqueness of the invariant probability measure
since both `Measure.dirac 0` and `Measure.dirac 1` are invariant. -/
theorem not_unique_invariant_id_real :
    IsMarkovKernel (Kernel.id : Kernel ℝ ℝ) ∧
      ∃ π₁ π₂ : Measure ℝ,
        IsProbabilityMeasure π₁ ∧ IsProbabilityMeasure π₂ ∧
        (Kernel.id : Kernel ℝ ℝ).Invariant π₁ ∧
        (Kernel.id : Kernel ℝ ℝ).Invariant π₂ ∧
        π₁ ≠ π₂ := by
  refine ⟨inferInstance, Measure.dirac (0 : ℝ), Measure.dirac (1 : ℝ), inferInstance,
    inferInstance, Measure.id_comp, Measure.id_comp, fun heq ↦ ?_⟩
  have h := congrArg (fun m : Measure ℝ ↦ m {(0 : ℝ)}) heq
  simp at h

end Witnesses

end ProbabilityTheory
