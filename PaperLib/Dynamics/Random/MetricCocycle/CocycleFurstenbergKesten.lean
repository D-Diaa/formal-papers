module

public import PaperLib.Dynamics.Semigroup.HausdorffSemidistance
public import PaperLib.Probability.Ergodic.SubadditiveCocycle
public import PaperLib.Probability.Ergodic.KingmanSubadditive
public import PaperLib.Probability.Ergodic.LyapunovExponent
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.SimpleFunc

/-!
# Random Dynamical Cocycles, Random Compact Attractors, and Furstenberg–Kesten Exponents

This module develops a unified foundation for discrete-time random dynamical systems over
measurable driving systems and their asymptotic invariants, proved entirely under standard Lean
axioms:

1. **Random dynamical cocycles** (`Dynamics.NonautonomousRandom.RandomDynamicalCocycle`):
   jointly measurable, fiberwise continuous cocycles `φ : ℕ → Ω → X → X` over a measurable map
   `θ : Ω → Ω`, together with their skew-product dynamics (`randomSkewProduct`), single-step
   generators (`RandomDynamicalCocycle.ofStep`), and linear continuous-equivalence cocycles
   (`RandomDynamicalCocycle.ofLinearEquivCocycle`) bridging `MeasureTheory.operatorCocycle`.
2. **Pullback random compact attractors** (`Dynamics.NonautonomousRandom.IsRandomCompactAttractor`):
   pullback `ω`-limit sets (`randomPullbackOmegaLimit`), pullback Hausdorff attraction, invariance,
   absorption, tempered random radii (`IsTempered`), the Crauel–Flandoli existence and uniqueness
   theorem (`existsUnique_randomCompactAttractor_of_absorbing`), nonemptiness, and measurability of
   fiberwise distance to the random attractor under a countable measurable dense selection.
3. **Kingman subadditive cocycle convergence**
   (`Dynamics.NonautonomousRandom.kingman_subadditive_cocycle_limit`):
   unified ergodic and measure-preserving limit theorems for subadditive cocycles, together with
   a metric Lipschitz-constant subadditive cocycle construction (`randomLipConst`).
4. **Furstenberg–Kesten top Lyapunov exponent**
   (`Dynamics.NonautonomousRandom.furstenbergKesten_topLyapunovExponent`):
   ergodic convergence of normalized logarithmic operator norms for linear cocycles, exponential
   orbit decay when the top Lyapunov exponent is strictly negative, and explicit positive and
   negative Lyapunov exponent witnesses.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Dynamics.NonautonomousRandom

/-! ### Section 1: Random Dynamical Cocycles -/

/-- A discrete-time random dynamical cocycle over a driving map `θ : Ω → Ω` on a measurable
topological state space `X`: jointly measurable in `(ω, x)` at each step, continuous in `x` for
every `(n, ω)`, equal to the identity at time `0`, and satisfying the cocycle identity
`φ (n + m) ω x = φ n (θ^[m] ω) (φ m ω x)`. -/
structure RandomDynamicalCocycle (Ω : Type*) (X : Type*)
    [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X] (θ : Ω → Ω) where
  /-- Underlying family of state-space transition maps. -/
  toFun : ℕ → Ω → X → X
  /-- Joint measurability of `(ω, x) ↦ toFun n ω x` for every `n : ℕ`. -/
  measurable_toFun : ∀ n : ℕ, Measurable (Function.uncurry (toFun n))
  /-- Fiberwise continuity of `x ↦ toFun n ω x` for every `n : ℕ` and `ω : Ω`. -/
  continuous_map : ∀ (n : ℕ) (ω : Ω), Continuous (toFun n ω)
  /-- Identity at time `0`. -/
  map_zero : ∀ (ω : Ω) (x : X), toFun 0 ω x = x
  /-- Cocycle composition law over iterates of `θ`. -/
  map_add : ∀ (n m : ℕ) (ω : Ω) (x : X),
    toFun (n + m) ω x = toFun n (θ^[m] ω) (toFun m ω x)

private def stepIterate {Ω X : Type*} (θ : Ω → Ω) (f : Ω → X → X) : ℕ → Ω → X → X
  | 0, _, x => x
  | n + 1, ω, x => f (θ^[n] ω) (stepIterate θ f n ω x)

private theorem stepIterate_add {Ω X : Type*} (θ : Ω → Ω) (f : Ω → X → X)
    (n m : ℕ) (ω : Ω) (x : X) :
    stepIterate θ f (n + m) ω x = stepIterate θ f n (θ^[m] ω) (stepIterate θ f m ω x) := by
  induction n with
  | zero => simp [stepIterate]
  | succ n ih =>
    rw [Nat.succ_add, stepIterate, ih, Function.iterate_add_apply, stepIterate]

private theorem measurable_stepIterate {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (θ : Ω → Ω) (hθ : Measurable θ) (f : Ω → X → X)
    (hf : Measurable (Function.uncurry f)) (n : ℕ) :
    Measurable (Function.uncurry (stepIterate θ f n)) := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    have hcomp : Function.uncurry (stepIterate θ f (n + 1)) =
        Function.uncurry f ∘ fun p : Ω × X ↦
          (θ^[n] p.1, Function.uncurry (stepIterate θ f n) p) := rfl
    rw [hcomp]
    exact hf.comp (((hθ.iterate n).comp measurable_fst).prodMk ih)

private theorem continuous_stepIterate {Ω X : Type*} [TopologicalSpace X] (θ : Ω → Ω)
    (f : Ω → X → X) (hf : ∀ ω, Continuous (f ω)) (n : ℕ) (ω : Ω) :
    Continuous (stepIterate θ f n ω) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact (hf (θ^[n] ω)).comp ih

section CocycleAPI

variable {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X] {θ : Ω → Ω}

/-- Coerce a `RandomDynamicalCocycle` to its underlying function `ℕ → Ω → X → X`. -/
instance instCoeFunRandomDynamicalCocycle :
    CoeFun (RandomDynamicalCocycle Ω X θ) (fun _ ↦ ℕ → Ω → X → X) :=
  ⟨RandomDynamicalCocycle.toFun⟩

attribute [simp] RandomDynamicalCocycle.map_zero RandomDynamicalCocycle.map_add

/-- Extensionality for random dynamical cocycles. -/
@[ext]
theorem RandomDynamicalCocycle.ext {φ ψ : RandomDynamicalCocycle Ω X θ}
    (h : ∀ (n : ℕ) (ω : Ω) (x : X), φ n ω x = ψ n ω x) : φ = ψ := by
  cases φ; cases ψ; congr; funext n ω x; exact h n ω x

/-- One-step cocycle recurrence on the left: `φ (n + 1) ω x = φ 1 (θ^[n] ω) (φ n ω x)`. -/
theorem RandomDynamicalCocycle.map_succ (φ : RandomDynamicalCocycle Ω X θ)
    (n : ℕ) (ω : Ω) (x : X) :
    φ (n + 1) ω x = φ 1 (θ^[n] ω) (φ n ω x) := by
  simpa [Nat.add_comm] using φ.map_add 1 n ω x

/-- One-step cocycle recurrence on the right: `φ (n + 1) ω x = φ n (θ ω) (φ 1 ω x)`. -/
theorem RandomDynamicalCocycle.map_succ_right (φ : RandomDynamicalCocycle Ω X θ)
    (n : ℕ) (ω : Ω) (x : X) :
    φ (n + 1) ω x = φ n (θ ω) (φ 1 ω x) := by
  simp

/-- Image of a set at time `0` is the set itself. -/
theorem RandomDynamicalCocycle.image_zero (φ : RandomDynamicalCocycle Ω X θ)
    (ω : Ω) (s : Set X) : φ 0 ω '' s = s := by
  ext y; simp

/-- Set-image form of the cocycle identity. -/
theorem RandomDynamicalCocycle.image_add (φ : RandomDynamicalCocycle Ω X θ)
    (n m : ℕ) (ω : Ω) (s : Set X) :
    φ (n + m) ω '' s = φ n (θ^[m] ω) '' (φ m ω '' s) := by
  ext y; simp [Set.mem_image]

/-- Set-image form of one-step recurrence on the left. -/
theorem RandomDynamicalCocycle.image_succ (φ : RandomDynamicalCocycle Ω X θ)
    (n : ℕ) (ω : Ω) (s : Set X) :
    φ (n + 1) ω '' s = φ 1 (θ^[n] ω) '' (φ n ω '' s) := by
  simpa [Nat.add_comm] using φ.image_add 1 n ω s

/-- Measurability of the fiber map `x ↦ φ n ω x` for fixed `n` and `ω`. -/
theorem RandomDynamicalCocycle.measurable_map (φ : RandomDynamicalCocycle Ω X θ)
    (n : ℕ) (ω : Ω) : Measurable (φ n ω) :=
  (φ.measurable_toFun n).comp (measurable_const.prodMk measurable_id)

/-- Measurability of `ω ↦ φ n ω x` for fixed `n` and `x`. -/
theorem RandomDynamicalCocycle.measurable_omega (φ : RandomDynamicalCocycle Ω X θ)
    (n : ℕ) (x : X) : Measurable (fun ω ↦ φ n ω x) :=
  (φ.measurable_toFun n).comp (measurable_id.prodMk measurable_const)

/-- The skew-product transformation `(ω, x) ↦ (θ ω, φ 1 ω x)` associated to a random dynamical
cocycle. -/
def randomSkewProduct (φ : RandomDynamicalCocycle Ω X θ) : Ω × X → Ω × X :=
  fun p ↦ (θ p.1, φ 1 p.1 p.2)

/-- Unapplied definitional equation for `randomSkewProduct`. -/
theorem randomSkewProduct_def (φ : RandomDynamicalCocycle Ω X θ) :
    randomSkewProduct φ = fun p ↦ (θ p.1, φ 1 p.1 p.2) := by rfl

/-- Evaluation formula for `randomSkewProduct`. -/
@[simp]
theorem randomSkewProduct_apply (φ : RandomDynamicalCocycle Ω X θ) (ω : Ω) (x : X) :
    randomSkewProduct φ (ω, x) = (θ ω, φ 1 ω x) := by rfl

/-- The `n`-th iterate of `randomSkewProduct φ` equals `(θ^[n] ω, φ n ω x)`. -/
theorem randomSkewProduct_iterate (φ : RandomDynamicalCocycle Ω X θ)
    (n : ℕ) (ω : Ω) (x : X) :
    (randomSkewProduct φ)^[n] (ω, x) = (θ^[n] ω, φ n ω x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, randomSkewProduct_apply,
      ← Function.iterate_succ_apply' θ n ω, ← φ.map_succ n ω x]

/-- Joint measurability of `randomSkewProduct φ` when the base map `θ` is measurable. -/
theorem measurable_randomSkewProduct (φ : RandomDynamicalCocycle Ω X θ) (hθ : Measurable θ) :
    Measurable (randomSkewProduct φ) :=
  (hθ.comp measurable_fst).prodMk (φ.measurable_toFun 1)

/-- Construct a `RandomDynamicalCocycle` by iterating a single-step jointly measurable,
fiberwise continuous random map `f : Ω → X → X` over a measurable driving map `θ`. -/
def RandomDynamicalCocycle.ofStep (θ : Ω → Ω) (hθ : Measurable θ)
    (f : Ω → X → X) (hf_meas : Measurable (Function.uncurry f))
    (hf_cont : ∀ ω, Continuous (f ω)) : RandomDynamicalCocycle Ω X θ where
  toFun := stepIterate θ f
  measurable_toFun := measurable_stepIterate θ hθ f hf_meas
  continuous_map := continuous_stepIterate θ f hf_cont
  map_zero _ _ := rfl
  map_add := stepIterate_add θ f

/-- Time-`1` evaluation of `RandomDynamicalCocycle.ofStep`. -/
@[simp]
theorem RandomDynamicalCocycle.ofStep_one (θ : Ω → Ω) (hθ : Measurable θ)
    (f : Ω → X → X) (hf_meas : Measurable (Function.uncurry f))
    (hf_cont : ∀ ω, Continuous (f ω)) (ω : Ω) (x : X) :
    RandomDynamicalCocycle.ofStep θ hθ f hf_meas hf_cont 1 ω x = f ω x := by rfl

/-- Step recurrence for `RandomDynamicalCocycle.ofStep`. -/
theorem RandomDynamicalCocycle.ofStep_succ (θ : Ω → Ω) (hθ : Measurable θ)
    (f : Ω → X → X) (hf_meas : Measurable (Function.uncurry f))
    (hf_cont : ∀ ω, Continuous (f ω)) (n : ℕ) (ω : Ω) (x : X) :
    RandomDynamicalCocycle.ofStep θ hθ f hf_meas hf_cont (n + 1) ω x =
      f (θ^[n] ω) (RandomDynamicalCocycle.ofStep θ hθ f hf_meas hf_cont n ω x) := by rfl

end CocycleAPI

section LinearEquivBridge

variable {Ω 𝕜 V : Type*} [MeasurableSpace Ω] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [MeasurableSpace V] [BorelSpace V]

private theorem measurable_uncurry_simpleFunc_clm
    (s : SimpleFunc Ω (V →L[𝕜] V)) :
    Measurable (fun p : Ω × V ↦ s p.1 p.2) := by
  intro u hu
  have hpre : (fun p : Ω × V ↦ s p.1 p.2) ⁻¹' u =
      ⋃ T ∈ s.range, (s ⁻¹' {T}) ×ˢ (T ⁻¹' u) := by
    ext ⟨ω, v⟩
    constructor
    · intro h
      exact Set.mem_iUnion₂.mpr ⟨s ω, s.mem_range_self ω, Set.mem_singleton (s ω), h⟩
    · intro h
      rcases Set.mem_iUnion₂.mp h with ⟨T, _, hω, hv⟩
      have hEq : s ω = T := Set.mem_singleton_iff.mp hω
      simpa [hEq] using hv
  rw [hpre]
  exact Finset.measurableSet_biUnion _ fun T _ ↦
    (s.measurableSet_fiber T).prod (T.continuous.measurable hu)

private theorem measurable_uncurry_of_stronglyMeasurable_clm
    {L : Ω → V →L[𝕜] V} (hL : StronglyMeasurable L) :
    Measurable (fun p : Ω × V ↦ L p.1 p.2) := by
  refine measurable_of_tendsto_metrizable
    (f := fun k (p : Ω × V) ↦ hL.approx k p.1 p.2)
    (fun k ↦ measurable_uncurry_simpleFunc_clm (hL.approx k))
    (tendsto_pi_nhds.mpr fun p ↦ ?_)
  exact ((ContinuousLinearMap.apply 𝕜 V p.2).continuous.tendsto (L p.1)).comp
    (hL.tendsto_approx p.1)

/-- Bridge `MeasureTheory.operatorCocycle` into a `RandomDynamicalCocycle` on any Borel normed
space `V` for a strongly measurable family of continuous linear equivalences `A : Ω → V ≃L[𝕜] V`.
-/
def RandomDynamicalCocycle.ofLinearEquivCocycle (θ : Ω → Ω) (hθ : Measurable θ)
    (A : Ω → V ≃L[𝕜] V) (hA : StronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V))) :
    RandomDynamicalCocycle Ω V θ where
  toFun n ω v := MeasureTheory.operatorCocycle θ A n ω v
  measurable_toFun n :=
    measurable_uncurry_of_stronglyMeasurable_clm (hA.operatorCocycle hθ n)
  continuous_map n ω := (MeasureTheory.operatorCocycle θ A n ω).continuous
  map_zero ω v := by simp [MeasureTheory.operatorCocycle_zero]
  map_add n m ω v := by
    rw [Nat.add_comm n m, MeasureTheory.operatorCocycle_add θ A m n ω,
      ContinuousLinearMap.comp_apply]

/-- Evaluation formula for `RandomDynamicalCocycle.ofLinearEquivCocycle`. -/
@[simp]
theorem RandomDynamicalCocycle.ofLinearEquivCocycle_apply (θ : Ω → Ω) (hθ : Measurable θ)
    (A : Ω → V ≃L[𝕜] V) (hA : StronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)))
    (n : ℕ) (ω : Ω) (v : V) :
    RandomDynamicalCocycle.ofLinearEquivCocycle θ hθ A hA n ω v =
      MeasureTheory.operatorCocycle θ A n ω v := by rfl

end LinearEquivBridge

section CocycleWitnesses

/-- The involutive measurable equivalence `Bool.not` on `Bool`. -/
def boolNotMeasurableEquiv : Bool ≃ᵐ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

/-- Evaluation of `boolNotMeasurableEquiv`. -/
@[simp]
theorem boolNotMeasurableEquiv_apply (b : Bool) : boolNotMeasurableEquiv b = !b := by rfl

/-- Evaluation of `boolNotMeasurableEquiv.symm`. -/
@[simp]
theorem boolNotMeasurableEquiv_symm_apply (b : Bool) : boolNotMeasurableEquiv.symm b = !b := by rfl

/-- Single-step contracting random affine map `x ↦ (1/2) x ± 1` driven by `Bool.not`. -/
noncomputable def contractingAffineStep (b : Bool) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x + if b then (1 : ℝ) else -1

/-- Unapplied definitional equation for `contractingAffineStep`. -/
theorem contractingAffineStep_def :
    contractingAffineStep = fun b x ↦ (1 / 2 : ℝ) * x + if b then (1 : ℝ) else -1 := by rfl

/-- Evaluation of `contractingAffineStep`. -/
@[simp]
theorem contractingAffineStep_apply (b : Bool) (x : ℝ) :
    contractingAffineStep b x = (1 / 2 : ℝ) * x + if b then (1 : ℝ) else -1 := by rfl

private theorem measurable_uncurry_contractingAffineStep :
    Measurable (Function.uncurry contractingAffineStep) :=
  (measurable_const.mul measurable_snd).add
    ((measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp measurable_fst)

private theorem continuous_contractingAffineStep (b : Bool) :
    Continuous (contractingAffineStep b) :=
  (continuous_const.mul continuous_id).add continuous_const

/-- The contracting random affine cocycle generated by `contractingAffineStep` over `Bool.not`. -/
noncomputable def contractingAffineCocycle :
    RandomDynamicalCocycle Bool ℝ boolNotMeasurableEquiv :=
  RandomDynamicalCocycle.ofStep boolNotMeasurableEquiv boolNotMeasurableEquiv.measurable
    contractingAffineStep measurable_uncurry_contractingAffineStep
    continuous_contractingAffineStep

/-- Positive witness: there exists a nontrivial `RandomDynamicalCocycle` with distinct fibers and
nonzero translation at the origin. -/
theorem exists_nontrivial_randomDynamicalCocycle :
    ∃ φ : RandomDynamicalCocycle Bool ℝ boolNotMeasurableEquiv,
      φ 1 true 0 ≠ φ 1 false 0 ∧ φ 1 true 0 ≠ 0 := by
  refine ⟨contractingAffineCocycle, ?_, ?_⟩
  · norm_num [contractingAffineCocycle]
  · norm_num [contractingAffineCocycle]

/-- Negative witness: a jointly measurable, fiberwise continuous family with identity at time `0`
need not satisfy the cocycle identity over `Bool.not`. -/
theorem exists_non_cocycle_family :
    ∃ ψ : ℕ → Bool → ℝ → ℝ,
      (∀ n, Measurable (Function.uncurry (ψ n))) ∧
      (∀ n b, Continuous (ψ n b)) ∧
      (∀ b x, ψ 0 b x = x) ∧
      ¬ ∀ n m b x,
        ψ (n + m) b x = ψ n (boolNotMeasurableEquiv^[m] b) (ψ m b x) := by
  refine ⟨fun n b x ↦ x + if b then (n : ℝ) else 0, ?_, ?_, ?_, ?_⟩
  · intro n
    exact measurable_snd.add
      ((measurable_of_finite (fun b : Bool ↦ if b then (n : ℝ) else 0)).comp measurable_fst)
  · intro _ _
    exact continuous_id.add continuous_const
  · intro _ _
    simp
  · intro h
    have h11 := h 1 1 true 0
    norm_num [boolNotMeasurableEquiv_apply] at h11

end CocycleWitnesses

/-! ### Section 2: Random Compact Attractors (Crauel–Flandoli Theorem) -/

section TemperedAPI

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A random scalar `r : Ω → ℝ` is tempered with respect to `θ : Ω ≃ᵐ Ω` if `|r|` has
subexponential growth along both backward and forward orbits of `θ`. -/
def IsTempered (θ : Ω ≃ᵐ Ω) (r : Ω → ℝ) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ ω : Ω,
    Tendsto (fun n : ℕ ↦ Real.exp (-ε * (n : ℝ)) * |r (θ.symm^[n] ω)|) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ Real.exp (-ε * (n : ℝ)) * |r (θ^[n] ω)|) atTop (𝓝 0)

/-- Unapplied definitional equation for `IsTempered`. -/
theorem isTempered_def (θ : Ω ≃ᵐ Ω) :
    IsTempered θ = fun r ↦ ∀ (ε : ℝ), 0 < ε → ∀ ω : Ω,
      Tendsto (fun n : ℕ ↦ Real.exp (-ε * (n : ℝ)) * |r (θ.symm^[n] ω)|) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ Real.exp (-ε * (n : ℝ)) * |r (θ^[n] ω)|) atTop (𝓝 0) := by rfl

/-- Characterization of `IsTempered`. -/
theorem isTempered_iff (θ : Ω ≃ᵐ Ω) (r : Ω → ℝ) :
    IsTempered θ r ↔ ∀ (ε : ℝ), 0 < ε → ∀ ω : Ω,
      Tendsto (fun n : ℕ ↦ Real.exp (-ε * (n : ℝ)) * |r (θ.symm^[n] ω)|) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ Real.exp (-ε * (n : ℝ)) * |r (θ^[n] ω)|) atTop (𝓝 0) := Iff.rfl

/-- Every constant random scalar is tempered. -/
theorem isTempered_const (θ : Ω ≃ᵐ Ω) (c : ℝ) : IsTempered θ (fun _ ↦ c) := by
  intro ε hε _
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-ε * (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hε) tendsto_natCast_atTop_atTop)
  have hprod : Tendsto (fun n : ℕ ↦ Real.exp (-ε * (n : ℝ)) * |c|) atTop (𝓝 0) := by
    simpa using hexp.mul_const |c|
  exact ⟨hprod, hprod⟩

/-- Any globally bounded random scalar is tempered. -/
theorem isTempered_of_bdd (θ : Ω ≃ᵐ Ω) {r : Ω → ℝ} {C : ℝ} (hC : ∀ ω, |r ω| ≤ C) :
    IsTempered θ r := by
  intro ε hε ω
  have hbound : Tendsto (fun n : ℕ ↦ Real.exp (-ε * (n : ℝ)) * |C|) atTop (𝓝 0) :=
    (isTempered_const θ C ε hε ω).1
  refine ⟨?_, ?_⟩
  · refine squeeze_zero (fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (fun _ ↦ ?_) hbound
    exact mul_le_mul_of_nonneg_left ((hC _).trans (le_abs_self C)) (Real.exp_pos _).le
  · refine squeeze_zero (fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (fun _ ↦ ?_) hbound
    exact mul_le_mul_of_nonneg_left ((hC _).trans (le_abs_self C)) (Real.exp_pos _).le

/-- Tempered scalars are closed under pointwise addition. -/
theorem IsTempered.add {θ : Ω ≃ᵐ Ω} {r₁ r₂ : Ω → ℝ}
    (h₁ : IsTempered θ r₁) (h₂ : IsTempered θ r₂) :
    IsTempered θ (fun ω ↦ r₁ ω + r₂ ω) := by
  intro ε hε ω
  have hsum_b : Tendsto (fun n : ℕ ↦ Real.exp (-ε * (n : ℝ)) * |r₁ (θ.symm^[n] ω)| +
      Real.exp (-ε * (n : ℝ)) * |r₂ (θ.symm^[n] ω)|) atTop (𝓝 0) := by
    simpa using (h₁ ε hε ω).1.add (h₂ ε hε ω).1
  have hsum_f : Tendsto (fun n : ℕ ↦ Real.exp (-ε * (n : ℝ)) * |r₁ (θ^[n] ω)| +
      Real.exp (-ε * (n : ℝ)) * |r₂ (θ^[n] ω)|) atTop (𝓝 0) := by
    simpa using (h₁ ε hε ω).2.add (h₂ ε hε ω).2
  refine ⟨?_, ?_⟩
  · refine squeeze_zero (fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (fun _ ↦ ?_) hsum_b
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le
  · refine squeeze_zero (fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (fun _ ↦ ?_) hsum_f
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le

/-- Tempered scalars are closed under scalar multiplication. -/
theorem IsTempered.const_mul {θ : Ω ≃ᵐ Ω} {r : Ω → ℝ}
    (h : IsTempered θ r) (c : ℝ) : IsTempered θ (fun ω ↦ c * r ω) := by
  intro ε hε ω
  refine ⟨?_, ?_⟩
  · simpa [abs_mul, mul_left_comm, mul_comm] using ((h ε hε ω).1.const_mul |c|)
  · simpa [abs_mul, mul_left_comm, mul_comm] using ((h ε hε ω).2.const_mul |c|)

/-- The universe of random sets contained in closed balls of tempered radius centered at `x₀`. -/
def temperedUniverse {X : Type*} [MetricSpace X] (θ : Ω ≃ᵐ Ω) (x₀ : X) : Set (Ω → Set X) :=
  {D | ∃ r : Ω → ℝ, IsTempered θ r ∧ ∀ ω, D ω ⊆ Metric.closedBall x₀ (r ω)}

/-- Characterization of membership in `temperedUniverse`. -/
theorem mem_temperedUniverse_iff {X : Type*} [MetricSpace X] (θ : Ω ≃ᵐ Ω) (x₀ : X)
    (D : Ω → Set X) :
    D ∈ temperedUniverse θ x₀ ↔
      ∃ r : Ω → ℝ, IsTempered θ r ∧ ∀ ω, D ω ⊆ Metric.closedBall x₀ (r ω) := Iff.rfl

/-- `temperedUniverse` is downward-closed under fiberwise set inclusion. -/
theorem temperedUniverse_downward_closed {X : Type*} [MetricSpace X] (θ : Ω ≃ᵐ Ω) (x₀ : X)
    ⦃D₁ D₂ : Ω → Set X⦄ (hD₂ : D₂ ∈ temperedUniverse θ x₀)
    (hsub : ∀ ω, D₁ ω ⊆ D₂ ω) : D₁ ∈ temperedUniverse θ x₀ := by
  rcases hD₂ with ⟨r, hr, hball⟩
  exact ⟨r, hr, fun ω ↦ (hsub ω).trans (hball ω)⟩

end TemperedAPI

section RandomAttractors

variable {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]

/-- The pullback `ω`-limit set of a random family of sets `K : Ω → Set X` under a random dynamical
cocycle `φ` driven by a measurable equivalence `θ : Ω ≃ᵐ Ω`. -/
def randomPullbackOmegaLimit (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ)
    (K : Ω → Set X) (ω : Ω) : Set X :=
  ⋂ N : ℕ, closure (⋃ n ≥ N, φ n (θ.symm^[n] ω) '' K (θ.symm^[n] ω))

/-- Unapplied definitional equation for `randomPullbackOmegaLimit`. -/
theorem randomPullbackOmegaLimit_def (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ)
    (K : Ω → Set X) :
    randomPullbackOmegaLimit θ φ K =
      fun ω ↦ ⋂ N : ℕ, closure (⋃ n ≥ N, φ n (θ.symm^[n] ω) '' K (θ.symm^[n] ω)) := by rfl

/-- Membership characterization of `randomPullbackOmegaLimit`. -/
theorem mem_randomPullbackOmegaLimit_iff (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ)
    (K : Ω → Set X) (ω : Ω) (x : X) :
    x ∈ randomPullbackOmegaLimit θ φ K ω ↔
      ∀ N : ℕ, x ∈ closure (⋃ n ≥ N, φ n (θ.symm^[n] ω) '' K (θ.symm^[n] ω)) := by
  simp [randomPullbackOmegaLimit]

/-- Pullback Hausdorff attraction: `A` pullback-attracts `D` if the Hausdorff semidistance from
`φ n (θ⁻ⁿ ω) (D (θ⁻ⁿ ω))` to `A ω` tends to `0` for every `ω`. -/
def RandomPullbackAttracts (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ)
    (A D : Ω → Set X) : Prop :=
  ∀ ω : Ω, Tendsto
    (fun n : ℕ ↦ Metric.hausdorffESemidist (φ n (θ.symm^[n] ω) '' D (θ.symm^[n] ω)) (A ω))
    atTop (𝓝 0)

/-- Unapplied definitional equation for `RandomPullbackAttracts`. -/
theorem randomPullbackAttracts_def (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ) :
    RandomPullbackAttracts θ φ = fun A D ↦ ∀ ω : Ω, Tendsto
      (fun n : ℕ ↦ Metric.hausdorffESemidist (φ n (θ.symm^[n] ω) '' D (θ.symm^[n] ω)) (A ω))
      atTop (𝓝 0) := by rfl

/-- Characterization of `RandomPullbackAttracts`. -/
theorem randomPullbackAttracts_iff (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ)
    (A D : Ω → Set X) :
    RandomPullbackAttracts θ φ A D ↔
      ∀ ω : Ω, Tendsto
        (fun n : ℕ ↦ Metric.hausdorffESemidist (φ n (θ.symm^[n] ω) '' D (θ.symm^[n] ω)) (A ω))
        atTop (𝓝 0) := Iff.rfl

/-- Strict invariance of a random set `A : Ω → Set X` under `φ`: `φ n ω '' A ω = A (θ^[n] ω)`. -/
def IsRandomInvariant (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ) (A : Ω → Set X) : Prop :=
  ∀ (n : ℕ) (ω : Ω), φ n ω '' A ω = A (θ^[n] ω)

/-- Unapplied definitional equation for `IsRandomInvariant`. -/
theorem isRandomInvariant_def (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ) :
    IsRandomInvariant θ φ = fun A ↦ ∀ (n : ℕ) (ω : Ω), φ n ω '' A ω = A (θ^[n] ω) := by rfl

/-- Characterization of `IsRandomInvariant`. -/
theorem isRandomInvariant_iff (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ) (A : Ω → Set X) :
    IsRandomInvariant θ φ A ↔ ∀ (n : ℕ) (ω : Ω), φ n ω '' A ω = A (θ^[n] ω) := Iff.rfl

/-- Pullback absorption of a universe `𝒟` by a random set `K`. -/
def IsRandomAbsorbing (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ)
    (𝒟 : Set (Ω → Set X)) (K : Ω → Set X) : Prop :=
  ∀ D ∈ 𝒟, ∀ ω : Ω, ∃ N : ℕ, ∀ n ≥ N, φ n (θ.symm^[n] ω) '' D (θ.symm^[n] ω) ⊆ K ω

/-- Unapplied definitional equation for `IsRandomAbsorbing`. -/
theorem isRandomAbsorbing_def (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ)
    (𝒟 : Set (Ω → Set X)) :
    IsRandomAbsorbing θ φ 𝒟 = fun K ↦
      ∀ D ∈ 𝒟, ∀ ω : Ω, ∃ N : ℕ, ∀ n ≥ N, φ n (θ.symm^[n] ω) '' D (θ.symm^[n] ω) ⊆ K ω := by rfl

/-- Characterization of `IsRandomAbsorbing`. -/
theorem isRandomAbsorbing_iff (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ)
    (𝒟 : Set (Ω → Set X)) (K : Ω → Set X) :
    IsRandomAbsorbing θ φ 𝒟 K ↔
      ∀ D ∈ 𝒟, ∀ ω : Ω, ∃ N : ℕ, ∀ n ≥ N, φ n (θ.symm^[n] ω) '' D (θ.symm^[n] ω) ⊆ K ω :=
  Iff.rfl

/-- A random compact `𝒟`-attractor for a random dynamical cocycle `φ` over `θ : Ω ≃ᵐ Ω`. -/
def IsRandomCompactAttractor (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ)
    (𝒟 : Set (Ω → Set X)) (A : Ω → Set X) : Prop :=
  (∀ ω : Ω, IsCompact (A ω)) ∧
  IsRandomInvariant θ φ A ∧
  (∀ D ∈ 𝒟, RandomPullbackAttracts θ φ A D) ∧
  A ∈ 𝒟

/-- Unapplied definitional equation for `IsRandomCompactAttractor`. -/
theorem isRandomCompactAttractor_def (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ)
    (𝒟 : Set (Ω → Set X)) :
    IsRandomCompactAttractor θ φ 𝒟 = fun A ↦
      (∀ ω : Ω, IsCompact (A ω)) ∧ IsRandomInvariant θ φ A ∧
      (∀ D ∈ 𝒟, RandomPullbackAttracts θ φ A D) ∧ A ∈ 𝒟 := by rfl

/-- Characterization of `IsRandomCompactAttractor`. -/
theorem isRandomCompactAttractor_iff (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ)
    (𝒟 : Set (Ω → Set X)) (A : Ω → Set X) :
    IsRandomCompactAttractor θ φ 𝒟 A ↔
      (∀ ω : Ω, IsCompact (A ω)) ∧ IsRandomInvariant θ φ A ∧
      (∀ D ∈ 𝒟, RandomPullbackAttracts θ φ A D) ∧ A ∈ 𝒟 := Iff.rfl

/-- Monotonicity of `randomPullbackOmegaLimit` in the family `K`. -/
theorem randomPullbackOmegaLimit_mono (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ)
    {K₁ K₂ : Ω → Set X} (hsub : ∀ ω, K₁ ω ⊆ K₂ ω) (ω : Ω) :
    randomPullbackOmegaLimit θ φ K₁ ω ⊆ randomPullbackOmegaLimit θ φ K₂ ω := by
  intro x hx
  rw [mem_randomPullbackOmegaLimit_iff] at hx ⊢
  intro N
  exact closure_mono (Set.iUnion₂_mono fun _ _ ↦ Set.image_mono (hsub _)) (hx N)

/-- Every `randomPullbackOmegaLimit` fiber is closed. -/
theorem isClosed_randomPullbackOmegaLimit (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ)
    (K : Ω → Set X) (ω : Ω) :
    IsClosed (randomPullbackOmegaLimit θ φ K ω) :=
  isClosed_iInter fun _ ↦ isClosed_closure

/-- Monotonicity of `RandomPullbackAttracts` in the attracting set `A` and antitonicity in `D`. -/
theorem RandomPullbackAttracts.mono {θ : Ω ≃ᵐ Ω} {φ : RandomDynamicalCocycle Ω X θ}
    {A₁ A₂ D₁ D₂ : Ω → Set X} (h : RandomPullbackAttracts θ φ A₁ D₂)
    (hA : ∀ ω, A₁ ω ⊆ A₂ ω) (hD : ∀ ω, D₁ ω ⊆ D₂ ω) :
    RandomPullbackAttracts θ φ A₂ D₁ := by
  intro ω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ω)
    (fun _ ↦ zero_le) (fun _ ↦ ?_)
  exact (Metric.hausdorffESemidist_mono_left (Set.image_mono (hD _))).trans
    (Metric.hausdorffESemidist_anti_right (hA ω))

private theorem tendsto_add_left_nat (c : ℕ) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun k ↦ c + f k) atTop atTop :=
  tendsto_atTop.mpr fun M ↦
    (hf.eventually_ge_atTop M).mono fun _ hk ↦ le_trans hk (Nat.le_add_left _ _)

private theorem iterate_symm_cancel_left (θ : Ω ≃ᵐ Ω) (n : ℕ) (ω : Ω) :
    θ^[n] (θ.symm^[n] ω) = ω :=
  Function.RightInverse.iterate θ.apply_symm_apply n ω

private theorem iterate_symm_cancel_right (θ : Ω ≃ᵐ Ω) (n : ℕ) (ω : Ω) :
    θ.symm^[n] (θ^[n] ω) = ω :=
  Function.LeftInverse.iterate θ.symm_apply_apply n ω

private theorem iterate_symm_add_cancel (θ : Ω ≃ᵐ Ω) (m n : ℕ) (ω : Ω) :
    θ^[n] (θ.symm^[m + n] ω) = θ.symm^[m] ω := by
  rw [Nat.add_comm m n, Function.iterate_add_apply, iterate_symm_cancel_left]

private theorem iterate_symm_apply_iterate (θ : Ω ≃ᵐ Ω) (n j : ℕ) (ω : Ω) :
    θ.symm^[n + j] (θ^[n] ω) = θ.symm^[j] ω := by
  rw [Nat.add_comm n j, Function.iterate_add_apply, iterate_symm_cancel_right]

/-- Sequential characterization of `randomPullbackOmegaLimit` in a metric space. -/
theorem mem_randomPullbackOmegaLimit_iff_exists_seq (θ : Ω ≃ᵐ Ω)
    (φ : RandomDynamicalCocycle Ω X θ) (K : Ω → Set X) (ω : Ω) (x : X) :
    x ∈ randomPullbackOmegaLimit θ φ K ω ↔
      ∃ (n : ℕ → ℕ) (y : ℕ → X),
        Tendsto n atTop atTop ∧
        (∀ k, y k ∈ K (θ.symm^[n k] ω)) ∧
        Tendsto (fun k ↦ φ (n k) (θ.symm^[n k] ω) (y k)) atTop (𝓝 x) := by
  constructor
  · intro hx
    rw [mem_randomPullbackOmegaLimit_iff] at hx
    have hstep : ∀ k : ℕ, ∃ m ≥ k, ∃ y ∈ K (θ.symm^[m] ω),
        dist (φ m (θ.symm^[m] ω) y) x < 1 / ((k : ℝ) + 1) := by
      intro k
      rcases Metric.mem_closure_iff.mp (hx k) (1 / ((k : ℝ) + 1)) (by positivity) with ⟨z, hz, hdz⟩
      rcases Set.mem_iUnion₂.mp hz with ⟨m, hm, y, hy, rfl⟩
      exact ⟨m, hm, y, hy, by simpa [dist_comm] using hdz⟩
    choose n hn y hy hdist using hstep
    refine ⟨n, y, tendsto_atTop_mono hn tendsto_id, hy, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun k hk ↦ (hdist k).trans (lt_of_le_of_lt (by gcongr) hN)⟩
  · rintro ⟨n, y, hn, hy, htend⟩
    rw [mem_randomPullbackOmegaLimit_iff]
    intro N
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [hn.eventually_ge_atTop N] with k hk
    exact Set.mem_iUnion₂.mpr ⟨n k, hk, y k, hy k, rfl⟩

/-- If `K` is closed and self-absorbing, then `randomPullbackOmegaLimit θ φ K ω ⊆ K ω`. -/
theorem randomPullbackOmegaLimit_subset_of_absorbing (θ : Ω ≃ᵐ Ω)
    (φ : RandomDynamicalCocycle Ω X θ) {K : Ω → Set X}
    (hK_closed : ∀ ω, IsClosed (K ω))
    (hK_self : ∀ ω, ∃ N : ℕ, ∀ n ≥ N, φ n (θ.symm^[n] ω) '' K (θ.symm^[n] ω) ⊆ K ω)
    (ω : Ω) :
    randomPullbackOmegaLimit θ φ K ω ⊆ K ω := by
  obtain ⟨N, hN⟩ := hK_self ω
  intro x hx
  exact closure_minimal (Set.iUnion₂_subset hN) (hK_closed ω)
    ((mem_randomPullbackOmegaLimit_iff θ φ K ω x).mp hx N)

/-- If `K` is compact and self-absorbing, then every fiber of `randomPullbackOmegaLimit θ φ K` is
compact. -/
theorem isCompact_randomPullbackOmegaLimit (θ : Ω ≃ᵐ Ω)
    (φ : RandomDynamicalCocycle Ω X θ) {K : Ω → Set X}
    (hK_compact : ∀ ω, IsCompact (K ω))
    (hK_self : ∀ ω, ∃ N : ℕ, ∀ n ≥ N, φ n (θ.symm^[n] ω) '' K (θ.symm^[n] ω) ⊆ K ω)
    (ω : Ω) :
    IsCompact (randomPullbackOmegaLimit θ φ K ω) :=
  (hK_compact ω).of_isClosed_subset
    (isClosed_randomPullbackOmegaLimit θ φ K ω)
    (randomPullbackOmegaLimit_subset_of_absorbing θ φ (fun ω' ↦ (hK_compact ω').isClosed)
      hK_self ω)

/-- If `K` is compact, nonempty, and self-absorbing, then every fiber of
`randomPullbackOmegaLimit θ φ K` is nonempty. -/
theorem nonempty_randomPullbackOmegaLimit (θ : Ω ≃ᵐ Ω)
    (φ : RandomDynamicalCocycle Ω X θ) {K : Ω → Set X}
    (hK_compact : ∀ ω, IsCompact (K ω))
    (hK_nonempty : ∀ ω, (K ω).Nonempty)
    (hK_self : ∀ ω, ∃ N : ℕ, ∀ n ≥ N, φ n (θ.symm^[n] ω) '' K (θ.symm^[n] ω) ⊆ K ω)
    (ω : Ω) :
    (randomPullbackOmegaLimit θ φ K ω).Nonempty := by
  obtain ⟨N, hN⟩ := hK_self ω
  choose y hy using fun k : ℕ ↦ hK_nonempty (θ.symm^[N + k] ω)
  have hmem : ∀ k : ℕ, φ (N + k) (θ.symm^[N + k] ω) (y k) ∈ K ω := fun k ↦
    hN (N + k) (Nat.le_add_right N k) ⟨y k, hy k, rfl⟩
  obtain ⟨x, _, ψ, hψ_mono, hψ_tend⟩ := (hK_compact ω).tendsto_subseq hmem
  exact ⟨x, (mem_randomPullbackOmegaLimit_iff_exists_seq θ φ K ω x).mpr
    ⟨fun k ↦ N + ψ k, fun k ↦ y (ψ k), tendsto_add_left_nat N hψ_mono.tendsto_atTop,
      fun k ↦ hy (ψ k), hψ_tend⟩⟩

/-- Forward invariance of `randomPullbackOmegaLimit` holds for every cocycle without compactness. -/
theorem image_randomPullbackOmegaLimit_subset (θ : Ω ≃ᵐ Ω)
    (φ : RandomDynamicalCocycle Ω X θ) (K : Ω → Set X) (n : ℕ) (ω : Ω) :
    φ n ω '' randomPullbackOmegaLimit θ φ K ω ⊆
      randomPullbackOmegaLimit θ φ K (θ^[n] ω) := by
  rintro _ ⟨x, hx, rfl⟩
  rcases (mem_randomPullbackOmegaLimit_iff_exists_seq θ φ K ω x).mp hx with
    ⟨m, y, hm, hy, htend⟩
  rw [mem_randomPullbackOmegaLimit_iff_exists_seq]
  refine ⟨fun k ↦ n + m k, y, tendsto_add_left_nat n hm,
    fun k ↦ by simpa [iterate_symm_apply_iterate] using hy k, ?_⟩
  refine (((φ.continuous_map n ω).tendsto x).comp htend).congr fun k ↦ ?_
  simp only [Function.comp_apply, iterate_symm_apply_iterate]
  rw [φ.map_add n (m k), iterate_symm_cancel_left]

/-- Strict invariance of `randomPullbackOmegaLimit θ φ K` when `K` is compact and self-absorbing. -/
theorem isRandomInvariant_randomPullbackOmegaLimit (θ : Ω ≃ᵐ Ω)
    (φ : RandomDynamicalCocycle Ω X θ) {K : Ω → Set X}
    (hK_compact : ∀ ω, IsCompact (K ω))
    (hK_self : ∀ ω, ∃ N : ℕ, ∀ n ≥ N, φ n (θ.symm^[n] ω) '' K (θ.symm^[n] ω) ⊆ K ω) :
    IsRandomInvariant θ φ (randomPullbackOmegaLimit θ φ K) := by
  intro n ω
  refine Set.Subset.antisymm (image_randomPullbackOmegaLimit_subset θ φ K n ω) ?_
  intro z hz
  rcases (mem_randomPullbackOmegaLimit_iff_exists_seq θ φ K (θ^[n] ω) z).mp hz with
    ⟨m, y, hm, hy, htend⟩
  obtain ⟨N, hN⟩ := hK_self ω
  obtain ⟨k₀, hk₀⟩ := (hm.eventually_ge_atTop (n + N)).exists_forall_of_atTop
  let j : ℕ → ℕ := fun k ↦ m (k₀ + k) - n
  have hmj : ∀ k, n + j k = m (k₀ + k) := fun k ↦
    Nat.add_sub_cancel' (le_trans (Nat.le_add_right n N) (hk₀ (k₀ + k) (Nat.le_add_right k₀ k)))
  have hjN : ∀ k, N ≤ j k := fun k ↦
    Nat.le_sub_of_add_le' (hk₀ (k₀ + k) (Nat.le_add_right k₀ k))
  have hy' : ∀ k, y (k₀ + k) ∈ K (θ.symm^[j k] ω) := fun k ↦ by
    have h1 := hy (k₀ + k)
    rwa [← hmj k, iterate_symm_apply_iterate] at h1
  let w : ℕ → X := fun k ↦ φ (j k) (θ.symm^[j k] ω) (y (k₀ + k))
  have hwK : ∀ k, w k ∈ K ω := fun k ↦ hN (j k) (hjN k) ⟨y (k₀ + k), hy' k, rfl⟩
  obtain ⟨x, _, ψ, hψ_mono, hψ_tend⟩ := (hK_compact ω).tendsto_subseq hwK
  have hshift : Tendsto (fun k ↦ k₀ + ψ k) atTop atTop :=
    tendsto_add_left_nat k₀ hψ_mono.tendsto_atTop
  have hxA : x ∈ randomPullbackOmegaLimit θ φ K ω := by
    rw [mem_randomPullbackOmegaLimit_iff_exists_seq]
    have hj_tend : Tendsto (fun k ↦ j (ψ k)) atTop atTop := by
      refine tendsto_atTop.mpr fun M ↦ ?_
      filter_upwards [(hm.comp hshift).eventually_ge_atTop (n + M)] with k hk
      exact Nat.le_sub_of_add_le' hk
    exact ⟨fun k ↦ j (ψ k), fun k ↦ y (k₀ + ψ k), hj_tend, fun k ↦ hy' (ψ k), hψ_tend⟩
  have hφ_tend₁ : Tendsto (fun k ↦ φ n ω (w (ψ k))) atTop (𝓝 (φ n ω x)) :=
    ((φ.continuous_map n ω).tendsto x).comp hψ_tend
  have hφ_tend₂ : Tendsto (fun k ↦ φ n ω (w (ψ k))) atTop (𝓝 z) := by
    refine (htend.comp hshift).congr fun k ↦ ?_
    change φ (m (k₀ + ψ k)) (θ.symm^[m (k₀ + ψ k)] (θ^[n] ω)) (y (k₀ + ψ k)) =
      φ n ω (φ (j (ψ k)) (θ.symm^[j (ψ k)] ω) (y (k₀ + ψ k)))
    rw [← hmj (ψ k), iterate_symm_apply_iterate, φ.map_add n (j (ψ k)), iterate_symm_cancel_left]
  exact ⟨x, hxA, tendsto_nhds_unique hφ_tend₁ hφ_tend₂⟩

private theorem eventually_image_subset_step_image (θ : Ω ≃ᵐ Ω)
    (φ : RandomDynamicalCocycle Ω X θ) {K D : Ω → Set X}
    (hD_abs : ∀ ω', ∃ N : ℕ, ∀ n ≥ N, φ n (θ.symm^[n] ω') '' D (θ.symm^[n] ω') ⊆ K ω')
    (ω : Ω) (M : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      φ n (θ.symm^[n] ω) '' D (θ.symm^[n] ω) ⊆
        φ M (θ.symm^[M] ω) '' K (θ.symm^[M] ω) := by
  obtain ⟨N', hN'⟩ := hD_abs (θ.symm^[M] ω)
  refine ⟨M + N', fun n hn ↦ ?_⟩
  let j := n - M
  have hMj : M + j = n := Nat.add_sub_cancel' (le_trans (Nat.le_add_right M N') hn)
  have hjN' : N' ≤ j := Nat.le_sub_of_add_le' hn
  rintro _ ⟨x, hx, rfl⟩
  rw [← hMj] at hx ⊢
  rw [φ.map_add M j, iterate_symm_add_cancel]
  have hsymm : θ.symm^[M + j] ω = θ.symm^[j] (θ.symm^[M] ω) := by
    rw [Nat.add_comm M j, Function.iterate_add_apply]
  rw [hsymm] at hx ⊢
  exact ⟨φ j (θ.symm^[j] (θ.symm^[M] ω)) x, hN' j hjN' ⟨x, hx, rfl⟩, rfl⟩

/-- Pullback attraction of every `D ∈ 𝒟` toward `randomPullbackOmegaLimit θ φ K` when `K` is
compact and `𝒟`-absorbing. -/
theorem randomPullbackAttracts_randomPullbackOmegaLimit (θ : Ω ≃ᵐ Ω)
    (φ : RandomDynamicalCocycle Ω X θ) {𝒟 : Set (Ω → Set X)} {K : Ω → Set X}
    (hK_compact : ∀ ω, IsCompact (K ω))
    (hK_abs : IsRandomAbsorbing θ φ 𝒟 K)
    {D : Ω → Set X} (hD : D ∈ 𝒟) :
    RandomPullbackAttracts θ φ (randomPullbackOmegaLimit θ φ K) D := by
  intro ω
  by_contra hnot
  rw [ENNReal.tendsto_atTop_zero] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  choose n hn hgt using hfreq
  have hn_tend : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hpt : ∀ k : ℕ, ∃ x ∈ D (θ.symm^[n k] ω),
      ε < Metric.infEDist (φ (n k) (θ.symm^[n k] ω) x) (randomPullbackOmegaLimit θ φ K ω) := by
    intro k
    rcases Metric.lt_hausdorffESemidist_iff.mp (hgt k) with ⟨z, ⟨x, hx, rfl⟩, hz⟩
    exact ⟨x, hx, hz⟩
  choose x hx hinf using hpt
  obtain ⟨N₀, hN₀⟩ := hK_abs D hD ω
  obtain ⟨k₀, hk₀⟩ := (hn_tend.eventually_ge_atTop N₀).exists_forall_of_atTop
  let z : ℕ → X := fun k ↦ φ (n (k₀ + k)) (θ.symm^[n (k₀ + k)] ω) (x (k₀ + k))
  have hzK : ∀ k, z k ∈ K ω := fun k ↦
    hN₀ (n (k₀ + k)) (hk₀ (k₀ + k) (Nat.le_add_right k₀ k)) ⟨x (k₀ + k), hx (k₀ + k), rfl⟩
  obtain ⟨zStar, _, ψ, hψ_mono, hψ_tend⟩ := (hK_compact ω).tendsto_subseq hzK
  have hzStar_mem : zStar ∈ randomPullbackOmegaLimit θ φ K ω := by
    rw [mem_randomPullbackOmegaLimit_iff]
    intro M
    obtain ⟨NM, hNM⟩ := eventually_image_subset_step_image θ φ (hK_abs D hD) ω M
    have hnψ_tend : Tendsto (fun k ↦ n (k₀ + ψ k)) atTop atTop :=
      hn_tend.comp (tendsto_add_left_nat k₀ hψ_mono.tendsto_atTop)
    refine mem_closure_of_tendsto hψ_tend ?_
    filter_upwards [hnψ_tend.eventually_ge_atTop NM] with k hk
    exact Set.mem_iUnion₂.mpr
      ⟨M, le_rfl, hNM (n (k₀ + ψ k)) hk ⟨x (k₀ + ψ k), hx (k₀ + ψ k), rfl⟩⟩
  have hed_tend : Tendsto (fun k ↦ edist (z (ψ k)) zStar) atTop (𝓝 0) := by
    have hc : Continuous (fun y : X ↦ edist y zStar) := continuous_id.edist continuous_const
    simpa [edist_self, Function.comp_def] using (hc.tendsto zStar).comp hψ_tend
  have hinf_tend : Tendsto
      (fun k ↦ Metric.infEDist (z (ψ k)) (randomPullbackOmegaLimit θ φ K ω)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hed_tend
      (fun _ ↦ zero_le) (fun _ ↦ Metric.infEDist_le_edist_of_mem hzStar_mem)
  have hε_le_zero : ε ≤ 0 :=
    ge_of_tendsto hinf_tend (Eventually.of_forall fun k ↦ (hinf (k₀ + ψ k)).le)
  exact (not_le_of_gt hε) hε_le_zero

/-- Any random compact attractor is contained in every closed random set that pullback-attracts
it. -/
theorem IsRandomCompactAttractor.subset_of_isClosed_attracts {θ : Ω ≃ᵐ Ω}
    {φ : RandomDynamicalCocycle Ω X θ} {𝒟 : Set (Ω → Set X)} {A B : Ω → Set X}
    (hA : IsRandomCompactAttractor θ φ 𝒟 A)
    (hB_closed : ∀ ω, IsClosed (B ω))
    (hB_attr : RandomPullbackAttracts θ φ B A) (ω : Ω) :
    A ω ⊆ B ω := by
  have hconst : ∀ n : ℕ,
      Metric.hausdorffESemidist (φ n (θ.symm^[n] ω) '' A (θ.symm^[n] ω)) (B ω) =
        Metric.hausdorffESemidist (A ω) (B ω) := fun n ↦ by
    rw [hA.2.1 n (θ.symm^[n] ω), iterate_symm_cancel_left]
  have htend : Tendsto (fun _ : ℕ ↦ Metric.hausdorffESemidist (A ω) (B ω)) atTop (𝓝 0) := by
    simpa [hconst] using hB_attr ω
  exact (hB_closed ω).hausdorffESemidist_eq_zero_iff.mp
    (tendsto_nhds_unique tendsto_const_nhds htend)

/-- Uniqueness of random compact `𝒟`-attractors. -/
theorem IsRandomCompactAttractor.eq_of_isRandomCompactAttractor {θ : Ω ≃ᵐ Ω}
    {φ : RandomDynamicalCocycle Ω X θ} {𝒟 : Set (Ω → Set X)} {A₁ A₂ : Ω → Set X}
    (h₁ : IsRandomCompactAttractor θ φ 𝒟 A₁)
    (h₂ : IsRandomCompactAttractor θ φ 𝒟 A₂) :
    A₁ = A₂ := by
  funext ω
  exact Set.Subset.antisymm
    (h₁.subset_of_isClosed_attracts (fun ω' ↦ (h₂.1 ω').isClosed) (h₂.2.2.1 A₁ h₁.2.2.2) ω)
    (h₂.subset_of_isClosed_attracts (fun ω' ↦ (h₁.1 ω').isClosed) (h₁.2.2.1 A₂ h₂.2.2.2) ω)

/-- Crauel–Flandoli theorem (explicit construction): if `𝒟` is downward-closed and `K ∈ 𝒟` is a
compact `𝒟`-absorbing random set, then `randomPullbackOmegaLimit θ φ K` is a random compact
`𝒟`-attractor. -/
theorem isRandomCompactAttractor_randomPullbackOmegaLimit (θ : Ω ≃ᵐ Ω)
    (φ : RandomDynamicalCocycle Ω X θ) {𝒟 : Set (Ω → Set X)} {K : Ω → Set X}
    (h𝒟 : ∀ ⦃D₁ D₂ : Ω → Set X⦄, D₂ ∈ 𝒟 → (∀ ω, D₁ ω ⊆ D₂ ω) → D₁ ∈ 𝒟)
    (hK_mem : K ∈ 𝒟)
    (hK_compact : ∀ ω, IsCompact (K ω))
    (hK_abs : IsRandomAbsorbing θ φ 𝒟 K) :
    IsRandomCompactAttractor θ φ 𝒟 (randomPullbackOmegaLimit θ φ K) := by
  have hK_self := hK_abs K hK_mem
  refine ⟨isCompact_randomPullbackOmegaLimit θ φ hK_compact hK_self,
    isRandomInvariant_randomPullbackOmegaLimit θ φ hK_compact hK_self,
    fun D hD ↦ randomPullbackAttracts_randomPullbackOmegaLimit θ φ hK_compact hK_abs hD, ?_⟩
  exact h𝒟 hK_mem (randomPullbackOmegaLimit_subset_of_absorbing θ φ
    (fun ω ↦ (hK_compact ω).isClosed) hK_self)

/-- Crauel–Flandoli existence and uniqueness theorem for random compact attractors. -/
theorem existsUnique_randomCompactAttractor_of_absorbing (θ : Ω ≃ᵐ Ω)
    (φ : RandomDynamicalCocycle Ω X θ) {𝒟 : Set (Ω → Set X)} {K : Ω → Set X}
    (h𝒟 : ∀ ⦃D₁ D₂ : Ω → Set X⦄, D₂ ∈ 𝒟 → (∀ ω, D₁ ω ⊆ D₂ ω) → D₁ ∈ 𝒟)
    (hK_mem : K ∈ 𝒟)
    (hK_compact : ∀ ω, IsCompact (K ω))
    (hK_abs : IsRandomAbsorbing θ φ 𝒟 K) :
    ∃! A : Ω → Set X, IsRandomCompactAttractor θ φ 𝒟 A :=
  ⟨randomPullbackOmegaLimit θ φ K,
    isRandomCompactAttractor_randomPullbackOmegaLimit θ φ h𝒟 hK_mem hK_compact hK_abs,
    fun _ hA ↦ hA.eq_of_isRandomCompactAttractor
      (isRandomCompactAttractor_randomPullbackOmegaLimit θ φ h𝒟 hK_mem hK_compact hK_abs)⟩

omit [MeasurableSpace X] in
private theorem infEDist_iInter_antitone_compact {T : ℕ → Set X} {K : Set X}
    (hanti : Antitone T) (hclosed : ∀ N, IsClosed (T N))
    (hK : IsCompact K) (hsub : ∃ N₀, T N₀ ⊆ K) (x : X) :
    Metric.infEDist x (⋂ N : ℕ, T N) = ⨆ N : ℕ, Metric.infEDist x (T N) := by
  refine le_antisymm ?_ (iSup_le fun N ↦ Metric.infEDist_anti (Set.iInter_subset T N))
  set r := ⨆ N : ℕ, Metric.infEDist x (T N)
  by_cases hr : r = ⊤
  · rw [hr]; exact le_top
  obtain ⟨N₀, hN₀⟩ := hsub
  have hpick : ∀ k : ℕ, ∃ y ∈ T (N₀ + k),
      edist x y < r + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    have hle : Metric.infEDist x (T (N₀ + k)) ≤ r := le_iSup (fun N ↦ Metric.infEDist x (T N)) _
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact Metric.infEDist_lt_iff.mp (lt_of_le_of_lt hle (ENNReal.lt_add_right hr hpos.ne'))
  choose y hy hdist using hpick
  have hyK : ∀ k : ℕ, y k ∈ K := fun k ↦ hN₀ (hanti (Nat.le_add_right N₀ k) (hy k))
  obtain ⟨yStar, _, ψ, hψ_mono, hψ_tend⟩ := hK.tendsto_subseq hyK
  have hyStar_mem : yStar ∈ ⋂ N : ℕ, T N := by
    rw [Set.mem_iInter]
    intro M
    refine (hclosed M).mem_of_tendsto hψ_tend ?_
    filter_upwards [(tendsto_add_left_nat N₀ hψ_mono.tendsto_atTop).eventually_ge_atTop M] with k hk
    exact hanti hk (hy (ψ k))
  have hed_tend : Tendsto (fun k ↦ edist x (y (ψ k))) atTop (𝓝 (edist x yStar)) :=
    ((continuous_const.edist continuous_id).tendsto yStar).comp hψ_tend
  have hr_tend : Tendsto (fun k ↦ r + ENNReal.ofReal (1 / ((ψ k : ℝ) + 1))) atTop (𝓝 r) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((ψ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
    have hof : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((ψ k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hinv
    simpa using tendsto_const_nhds.add hof
  have hed_le : edist x yStar ≤ r :=
    le_of_tendsto_of_tendsto hed_tend hr_tend (Eventually.of_forall fun k ↦ (hdist (ψ k)).le)
  exact (Metric.infEDist_le_edist_of_mem hyStar_mem).trans hed_le

omit [MeasurableSpace X] in
private theorem infEDist_image_closure_range {f : X → X} (hf : Continuous f)
    (d : ℕ → X) (x : X) :
    Metric.infEDist x (f '' closure (Set.range d)) = ⨅ k : ℕ, edist x (f (d k)) := by
  have himg : f '' Set.range d = Set.range (fun k ↦ f (d k)) := by
    ext y; simp [Set.mem_image, Set.mem_range]
  have hcl : closure (f '' closure (Set.range d)) = closure (Set.range (fun k ↦ f (d k))) := by
    refine Set.Subset.antisymm ?_ ?_
    · refine closure_minimal ?_ isClosed_closure
      calc f '' closure (Set.range d)
          ⊆ closure (f '' Set.range d) := image_closure_subset_closure_image hf
        _ = closure (Set.range (fun k ↦ f (d k))) := by rw [himg]
    · exact closure_mono (himg ▸ Set.image_mono subset_closure)
  rw [← Metric.infEDist_closure, hcl, Metric.infEDist_closure]
  exact le_antisymm
    (le_iInf fun k ↦ Metric.infEDist_le_edist_of_mem ⟨k, rfl⟩)
    (Metric.le_infEDist.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ iInf_le (fun j ↦ edist x (f (d j))) k)

/-- Measurability of the fiberwise extended distance `ω ↦ Metric.infEDist x (A ω)` to the random
attractor `A = randomPullbackOmegaLimit θ φ K` whenever `K` is compact, self-absorbing, and admits
a countable measurable dense selection. -/
theorem measurable_infEDist_randomPullbackOmegaLimit [OpensMeasurableSpace X]
    (θ : Ω ≃ᵐ Ω) (φ : RandomDynamicalCocycle Ω X θ) {K : Ω → Set X}
    (hK_compact : ∀ ω, IsCompact (K ω))
    (hK_self : ∀ ω, ∃ N : ℕ, ∀ n ≥ N, φ n (θ.symm^[n] ω) '' K (θ.symm^[n] ω) ⊆ K ω)
    (hK_dense : ∃ d : ℕ → Ω → X,
      (∀ k, Measurable (d k)) ∧ ∀ ω, closure (Set.range (fun k ↦ d k ω)) = K ω)
    (x : X) :
    Measurable (fun ω ↦ Metric.infEDist x (randomPullbackOmegaLimit θ φ K ω)) := by
  rcases hK_dense with ⟨d, hd_meas, hd_dense⟩
  let T : ℕ → Ω → Set X := fun N ω ↦
    closure (⋃ n ≥ N, φ n (θ.symm^[n] ω) '' K (θ.symm^[n] ω))
  have hEq : (fun ω ↦ Metric.infEDist x (randomPullbackOmegaLimit θ φ K ω)) =
      fun ω ↦ ⨆ N : ℕ, Metric.infEDist x (T N ω) := by
    funext ω
    have hanti : Antitone (fun N ↦ T N ω) := fun N₁ N₂ hN ↦
      closure_mono (Set.iUnion₂_subset fun n hn ↦
        Set.subset_iUnion₂_of_subset n (le_trans hN hn) Subset.rfl)
    have hsub : ∃ N₀, T N₀ ω ⊆ K ω := by
      obtain ⟨N₀, hN₀⟩ := hK_self ω
      exact ⟨N₀, closure_minimal (Set.iUnion₂_subset hN₀) (hK_compact ω).isClosed⟩
    exact infEDist_iInter_antitone_compact hanti (fun _ ↦ isClosed_closure) (hK_compact ω) hsub x
  rw [hEq]
  refine Measurable.iSup fun N ↦ ?_
  have hT_eq : (fun ω ↦ Metric.infEDist x (T N ω)) =
      fun ω ↦ ⨅ n : {n : ℕ // N ≤ n}, ⨅ k : ℕ,
        edist x (φ n.1 (θ.symm^[n.1] ω) (d k (θ.symm^[n.1] ω))) := by
    funext ω
    simp only [T, Metric.infEDist_closure]
    have hiUnion : Metric.infEDist x (⋃ n ≥ N, φ n (θ.symm^[n] ω) '' K (θ.symm^[n] ω)) =
        ⨅ n : {n : ℕ // N ≤ n},
          Metric.infEDist x (φ n.1 (θ.symm^[n.1] ω) '' K (θ.symm^[n.1] ω)) := by
      refine le_antisymm
        (le_iInf fun ⟨n, hn⟩ ↦ Metric.infEDist_anti (Set.subset_iUnion₂_of_subset n hn Subset.rfl))
        (Metric.le_infEDist.mpr fun y hy ↦ ?_)
      rcases Set.mem_iUnion₂.mp hy with ⟨n, hn, hyn⟩
      exact (iInf_le _ ⟨n, hn⟩).trans (Metric.infEDist_le_edist_of_mem hyn)
    rw [hiUnion]
    congr 1
    funext ⟨n, _⟩
    rw [← hd_dense (θ.symm^[n] ω)]
    exact infEDist_image_closure_range (φ.continuous_map n (θ.symm^[n] ω))
      (fun k ↦ d k (θ.symm^[n] ω)) x
  rw [hT_eq]
  refine Measurable.iInf fun ⟨n, _⟩ ↦ Measurable.iInf fun k ↦ ?_
  have hθn : Measurable (θ.symm^[n]) := θ.symm.measurable.iterate n
  have hφd : Measurable (fun ω ↦ φ n (θ.symm^[n] ω) (d k (θ.symm^[n] ω))) :=
    (φ.measurable_toFun n).comp (hθn.prodMk ((hd_meas k).comp hθn))
  exact (continuous_const.edist continuous_id).measurable.comp hφd

end RandomAttractors

section RandomAttractorWitnesses

private theorem abs_contractingAffineCocycle_le (n : ℕ) (b : Bool) (x : ℝ) :
    |contractingAffineCocycle n b x| ≤ (1 / 2 : ℝ) ^ n * |x| + 2 := by
  suffices h : |contractingAffineCocycle n b x| ≤
      (1 / 2 : ℝ) ^ n * |x| + 2 * (1 - (1 / 2 : ℝ) ^ n) by
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  induction n with
  | zero => simp [contractingAffineCocycle]
  | succ n ih =>
    rw [contractingAffineCocycle.map_succ]
    change |contractingAffineStep (boolNotMeasurableEquiv^[n] b)
      (contractingAffineCocycle n b x)| ≤ _
    rw [contractingAffineStep_apply]
    have hite : |(if boolNotMeasurableEquiv^[n] b then (1 : ℝ) else -1)| = 1 := by
      cases boolNotMeasurableEquiv^[n] b <;> norm_num
    calc |(1 / 2 : ℝ) * contractingAffineCocycle n b x +
            if boolNotMeasurableEquiv^[n] b then (1 : ℝ) else -1|
        ≤ |(1 / 2 : ℝ) * contractingAffineCocycle n b x| +
            |(if boolNotMeasurableEquiv^[n] b then (1 : ℝ) else -1)| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |contractingAffineCocycle n b x| + 1 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), hite]
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * |x| + 2 * (1 - (1 / 2 : ℝ) ^ n)) + 1 := by linarith
      _ = (1 / 2 : ℝ) ^ (n + 1) * |x| + 2 * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
          rw [pow_succ']; ring

/-- Positive witness: `contractingAffineCocycle` admits a unique nonempty compact random attractor
for the tempered universe on `ℝ` over `boolNotMeasurableEquiv`. -/
theorem existsUnique_contractingAffine_randomCompactAttractor :
    ∃! A : Bool → Set ℝ,
      IsRandomCompactAttractor boolNotMeasurableEquiv contractingAffineCocycle
        (temperedUniverse boolNotMeasurableEquiv 0) A ∧
      ∀ b : Bool, (A b).Nonempty := by
  let K : Bool → Set ℝ := fun _ ↦ Metric.closedBall (0 : ℝ) 4
  have hK_mem : K ∈ temperedUniverse boolNotMeasurableEquiv 0 :=
    ⟨fun _ ↦ 4, isTempered_const boolNotMeasurableEquiv 4, fun _ ↦ Subset.rfl⟩
  have hK_compact : ∀ b : Bool, IsCompact (K b) := fun _ ↦ isCompact_closedBall 0 4
  have hK_abs : IsRandomAbsorbing boolNotMeasurableEquiv contractingAffineCocycle
      (temperedUniverse boolNotMeasurableEquiv 0) K := by
    intro D hD b
    rcases hD with ⟨r, hr, hball⟩
    have htend := (hr (Real.log 2) (Real.log_pos (by norm_num)) b).1
    have hpow_eq : ∀ n : ℕ, Real.exp (-Real.log 2 * (n : ℝ)) = (1 / 2 : ℝ) ^ n := by
      intro n
      rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num),
        one_div, inv_pow]
    have htend' : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * |r (boolNotMeasurableEquiv.symm^[n] b)|)
        atTop (𝓝 0) :=
      htend.congr fun n ↦ by rw [hpow_eq n]
    obtain ⟨N, hN⟩ :=
      (htend'.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx_le : |x| ≤ |r (boolNotMeasurableEquiv.symm^[n] b)| := by
      have hxb := Metric.mem_closedBall.mp (hball _ hx)
      rw [Real.dist_eq, sub_zero] at hxb
      exact hxb.trans (le_abs_self _)
    have hstep := abs_contractingAffineCocycle_le n (boolNotMeasurableEquiv.symm^[n] b) x
    have hmul : (1 / 2 : ℝ) ^ n * |x| ≤
        (1 / 2 : ℝ) ^ n * |r (boolNotMeasurableEquiv.symm^[n] b)| :=
      mul_le_mul_of_nonneg_left hx_le (by positivity)
    have hlt : (1 / 2 : ℝ) ^ n * |r (boolNotMeasurableEquiv.symm^[n] b)| < 1 := hN n hn
    change dist (contractingAffineCocycle n (boolNotMeasurableEquiv.symm^[n] b) x) 0 ≤ 4
    rw [Real.dist_eq, sub_zero]
    linarith
  have hA := isRandomCompactAttractor_randomPullbackOmegaLimit boolNotMeasurableEquiv
    contractingAffineCocycle
    (fun _ _ hD hsub ↦ temperedUniverse_downward_closed boolNotMeasurableEquiv 0 hD hsub)
    hK_mem hK_compact hK_abs
  have hA_ne : ∀ b : Bool,
      (randomPullbackOmegaLimit boolNotMeasurableEquiv contractingAffineCocycle K b).Nonempty :=
    nonempty_randomPullbackOmegaLimit boolNotMeasurableEquiv contractingAffineCocycle
      hK_compact (fun _ ↦ ⟨0, by simp [K]⟩) (hK_abs K hK_mem)
  exact ⟨randomPullbackOmegaLimit boolNotMeasurableEquiv contractingAffineCocycle K,
    ⟨hA, hA_ne⟩, fun _ ⟨hA', _⟩ ↦ hA'.eq_of_isRandomCompactAttractor hA⟩

/-- Expanding random doubling cocycle `x ↦ 2 x` over `boolNotMeasurableEquiv`. -/
noncomputable def expandingDoubleCocycle :
    RandomDynamicalCocycle Bool ℝ boolNotMeasurableEquiv :=
  RandomDynamicalCocycle.ofStep boolNotMeasurableEquiv boolNotMeasurableEquiv.measurable
    (fun _ x ↦ (2 : ℝ) * x) (measurable_const.mul measurable_snd)
    (fun _ ↦ continuous_const.mul continuous_id)

private theorem expandingDoubleCocycle_apply (n : ℕ) (b : Bool) (x : ℝ) :
    expandingDoubleCocycle n b x = (2 : ℝ) ^ n * x := by
  induction n with
  | zero => simp [expandingDoubleCocycle]
  | succ n ih =>
    rw [expandingDoubleCocycle.map_succ]
    change (2 : ℝ) * expandingDoubleCocycle n b x = (2 : ℝ) ^ (n + 1) * x
    rw [ih, pow_succ']; ring

/-- Negative witness: the expanding doubling cocycle has no random compact attractor for the
tempered universe on `ℝ`. -/
theorem not_exists_expandingDouble_randomCompactAttractor :
    ¬ ∃ A : Bool → Set ℝ,
      IsRandomCompactAttractor boolNotMeasurableEquiv expandingDoubleCocycle
        (temperedUniverse boolNotMeasurableEquiv 0) A := by
  rintro ⟨A, hA_comp, _, hA_attr, _⟩
  let D : Bool → Set ℝ := fun _ ↦ Metric.closedBall (0 : ℝ) 1
  have hD : D ∈ temperedUniverse boolNotMeasurableEquiv 0 :=
    ⟨fun _ ↦ 1, isTempered_const boolNotMeasurableEquiv 1, fun _ ↦ Subset.rfl⟩
  obtain ⟨R, hR⟩ := (hA_comp true).isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp (hA_attr D hD true) (1 : ℝ≥0∞) one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max R 0 + 2) (N : ℝ))
  have hnN : N ≤ n := Nat.le_of_lt (Nat.cast_lt.mp (lt_of_le_of_lt (le_max_right _ _) hn))
  have h2n : max R 0 + 2 < (2 : ℝ) ^ n := by
    have hlin : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    exact lt_trans (lt_of_le_of_lt (le_max_left _ _) hn) hlin
  have hmem : (2 : ℝ) ^ n ∈
      expandingDoubleCocycle n (boolNotMeasurableEquiv.symm^[n] true) ''
        D (boolNotMeasurableEquiv.symm^[n] true) :=
    ⟨1, by simp [D], by simp [expandingDoubleCocycle_apply]⟩
  have hdist_ge : (1 : ℝ≥0∞) < Metric.infEDist ((2 : ℝ) ^ n) (A true) := by
    have hge2 : (2 : ℝ≥0∞) ≤ Metric.infEDist ((2 : ℝ) ^ n) (A true) := by
      refine Metric.le_infEDist.mpr fun y hy ↦ ?_
      have hyR : |y| ≤ R := by
        simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR hy)
      have hsub : (2 : ℝ) ≤ dist ((2 : ℝ) ^ n) y := by
        rw [Real.dist_eq]
        have hy_le : y ≤ max R 0 := (le_abs_self y).trans (hyR.trans (le_max_left _ _))
        have hpos : (2 : ℝ) ≤ (2 : ℝ) ^ n - y := by linarith
        exact hpos.trans (le_abs_self _)
      rw [edist_dist]
      exact (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2) ▸ ENNReal.ofReal_le_ofReal hsub
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) hge2
  exact not_lt_of_ge ((Metric.infEDist_le_hausdorffESemidist hmem).trans (hN n hnN)) hdist_ge

/-- Negative witness for `IsTempered`: the exponential scalar `k ↦ exp k` is not tempered over
the unit shift on `ℤ`. -/
theorem exists_not_isTempered :
    ∃ (θ : ℤ ≃ᵐ ℤ) (r : ℤ → ℝ), ¬ IsTempered θ r := by
  let θ : ℤ ≃ᵐ ℤ :=
    { toFun := fun k ↦ k + 1
      invFun := fun k ↦ k - 1
      left_inv := fun k ↦ by ring
      right_inv := fun k ↦ by ring
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  refine ⟨θ, fun k ↦ Real.exp (k : ℝ), fun h ↦ ?_⟩
  have htend := (h (1 / 2) (by norm_num) 0).2
  have hiter : ∀ n : ℕ, θ^[n] 0 = (n : ℤ) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      change (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ)
      push_cast; ring
  have hge : ∀ n : ℕ,
      (1 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) * (n : ℝ)) * |Real.exp ((θ^[n] 0 : ℤ) : ℝ)| := by
    intro n
    rw [hiter n, Int.cast_natCast, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.one_le_exp (by linarith : (0 : ℝ) ≤ -(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ))
  have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hge)
  linarith

end RandomAttractorWitnesses

/-! ### Section 3: Kingman Subadditive Cocycle Convergence -/

section KingmanConvergence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Kingman's ergodic subadditive cocycle limit theorem: on a probability space with an ergodic
base transformation `θ` and an integrable subadditive cocycle `F` whose normalized expectations
are bounded below, the subadditive constant `γ = subadditiveConstant F μ` is the infimum and limit
of `(∫ F n) / n`, and `F n ω / n → γ` both `μ`-a.e. and in `L¹(μ)`. -/
theorem kingman_subadditive_cocycle_limit {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω → Ω} {F : ℕ → Ω → ℝ} (hθ : Ergodic θ μ)
    (hF : MeasureTheory.IsSubadditiveCocycle θ F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    (∀ n : ℕ, 1 ≤ n →
        MeasureTheory.subadditiveConstant F μ ≤ (∫ ω, F n ω ∂μ) / (n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) atTop
      (𝓝 (MeasureTheory.subadditiveConstant F μ)) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ F n ω / (n : ℝ)) atTop
      (𝓝 (MeasureTheory.subadditiveConstant F μ))) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, |F n ω / (n : ℝ) - MeasureTheory.subadditiveConstant F μ| ∂μ)
      atTop (𝓝 0) :=
  ⟨fun _ hn ↦ MeasureTheory.subadditiveConstant_le_integral_div hbdd hn,
   hF.tendsto_integral_div_subadditiveConstant hθ.toMeasurePreserving hbdd,
   hθ.ae_tendsto_div_subadditiveConstant hF hbdd,
   hθ.tendsto_integral_abs_div_sub_subadditiveConstant hF hbdd⟩

/-- Non-ergodic Kingman subadditive cocycle limit theorem for a finite measure-preserving
transformation `θ`: `F n ω / n` converges `μ`-a.e. and in `L¹(μ)` to the `θ`-invariant integrable
limit `MeasureTheory.subadditiveLimit θ F μ`, whose integral equals `subadditiveConstant F μ`. -/
theorem kingman_subadditive_cocycle_limit_measurePreserving {μ : Measure Ω} [IsFiniteMeasure μ]
    {θ : Ω → Ω} {F : ℕ → Ω → ℝ} (hθ : MeasurePreserving θ μ μ)
    (hF : MeasureTheory.IsSubadditiveCocycle θ F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    Measurable[MeasurableSpace.invariants θ] (MeasureTheory.subadditiveLimit θ F μ) ∧
    (MeasureTheory.subadditiveLimit θ F μ ∘ θ = MeasureTheory.subadditiveLimit θ F μ) ∧
    Integrable (MeasureTheory.subadditiveLimit θ F μ) μ ∧
    (∫ ω, MeasureTheory.subadditiveLimit θ F μ ω ∂μ = MeasureTheory.subadditiveConstant F μ) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ F n ω / (n : ℝ)) atTop
      (𝓝 (MeasureTheory.subadditiveLimit θ F μ ω))) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, |F n ω / (n : ℝ) - MeasureTheory.subadditiveLimit θ F μ ω| ∂μ)
      atTop (𝓝 0) :=
  ⟨MeasureTheory.measurable_invariants_subadditiveLimit θ F μ,
   MeasureTheory.subadditiveLimit_comp θ F μ,
   MeasureTheory.integrable_subadditiveLimit hθ hF hbdd,
   MeasureTheory.integral_subadditiveLimit hθ hF hbdd,
   MeasureTheory.ae_tendsto_subadditiveLimit hθ hF hbdd,
   MeasureTheory.tendsto_integral_abs_sub_subadditiveLimit hθ hF hbdd⟩

/-- Optimal real Lipschitz constant of a self-map `f : X → X` on a metric space. -/
noncomputable def randomLipConst {X : Type*} [MetricSpace X] (f : X → X) : ℝ :=
  sSup {r : ℝ | ∃ x y : X, x ≠ y ∧ r = dist (f x) (f y) / dist x y}

/-- Unapplied definitional equation for `randomLipConst`. -/
theorem randomLipConst_def {X : Type*} [MetricSpace X] :
    (randomLipConst : (X → X) → ℝ) =
      fun f ↦ sSup {r : ℝ | ∃ x y : X, x ≠ y ∧ r = dist (f x) (f y) / dist x y} := by rfl

private theorem bddAbove_lipQuotients {X : Type*} [MetricSpace X] {f : X → X} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    BddAbove {r : ℝ | ∃ x y : X, x ≠ y ∧ r = dist (f x) (f y) / dist x y} := by
  refine ⟨(K : ℝ), ?_⟩
  rintro r ⟨x, y, hxy, rfl⟩
  exact (div_le_iff₀ (dist_pos.mpr hxy)).mpr (hf.dist_le_mul x y)

/-- Nonnegativity of `randomLipConst` for a Lipschitz map on a nontrivial metric space. -/
theorem randomLipConst_nonneg {X : Type*} [MetricSpace X] [Nontrivial X]
    {f : X → X} (hf : ∃ K : ℝ≥0, LipschitzWith K f) : 0 ≤ randomLipConst f := by
  rcases hf with ⟨K, hK⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact le_trans (div_nonneg dist_nonneg dist_nonneg)
    (le_csSup (bddAbove_lipQuotients hK) ⟨x, y, hxy, rfl⟩)

/-- Distance bound `dist (f x) (f y) ≤ randomLipConst f * dist x y` for any Lipschitz map `f`. -/
theorem dist_le_randomLipConst_mul {X : Type*} [MetricSpace X]
    {f : X → X} (hf : ∃ K : ℝ≥0, LipschitzWith K f) (x y : X) :
    dist (f x) (f y) ≤ randomLipConst f * dist x y := by
  by_cases hxy : x = y
  · simp [hxy]
  · rcases hf with ⟨K, hK⟩
    exact (div_le_iff₀ (dist_pos.mpr hxy)).mp
      (le_csSup (bddAbove_lipQuotients hK) ⟨x, y, hxy, rfl⟩)

/-- Submultiplicativity of `randomLipConst` under composition of Lipschitz maps. -/
theorem randomLipConst_comp_le {X : Type*} [MetricSpace X] [Nontrivial X]
    {f g : X → X} (hf : ∃ K : ℝ≥0, LipschitzWith K f)
    (hg : ∃ L : ℝ≥0, LipschitzWith L g) :
    randomLipConst (g ∘ f) ≤ randomLipConst g * randomLipConst f := by
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
  have hne : {r : ℝ | ∃ x y : X, x ≠ y ∧ r = dist (g (f x)) (g (f y)) / dist x y}.Nonempty :=
    ⟨dist (g (f x₀)) (g (f y₀)) / dist x₀ y₀, x₀, y₀, hxy₀, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨x, y, hxy, rfl⟩
  refine (div_le_iff₀ (dist_pos.mpr hxy)).mpr ?_
  calc dist (g (f x)) (g (f y))
      ≤ randomLipConst g * dist (f x) (f y) := dist_le_randomLipConst_mul hg (f x) (f y)
    _ ≤ randomLipConst g * (randomLipConst f * dist x y) :=
        mul_le_mul_of_nonneg_left (dist_le_randomLipConst_mul hf x y) (randomLipConst_nonneg hg)
    _ = (randomLipConst g * randomLipConst f) * dist x y := by ring

/-- Logarithmic Lipschitz constants of a fiberwise Lipschitz `RandomDynamicalCocycle` form a
subadditive cocycle whenever they are positive and integrable. -/
theorem isSubadditiveCocycle_log_randomLipConst {X : Type*} [MetricSpace X] [Nontrivial X]
    [MeasurableSpace X] {θ : Ω → Ω} {μ : Measure Ω}
    (φ : RandomDynamicalCocycle Ω X θ)
    (hlip : ∀ (n : ℕ), 1 ≤ n → ∀ ω, ∃ K : ℝ≥0, LipschitzWith K (φ n ω))
    (hpos : ∀ (n : ℕ), 1 ≤ n → ∀ ω, 0 < randomLipConst (φ n ω))
    (hint : ∀ (n : ℕ), 1 ≤ n → Integrable (fun ω ↦ Real.log (randomLipConst (φ n ω))) μ) :
    MeasureTheory.IsSubadditiveCocycle θ (fun n ω ↦ Real.log (randomLipConst (φ n ω))) μ := by
  refine MeasureTheory.IsSubadditiveCocycle.of_forall_le hint fun m n hm hn ω ↦ ?_
  have hcomp : φ (m + n) ω = φ n (θ^[m] ω) ∘ φ m ω := by
    funext x
    rw [Nat.add_comm m n, φ.map_add n m ω x, Function.comp_apply]
  have hle : randomLipConst (φ (m + n) ω) ≤
      randomLipConst (φ n (θ^[m] ω)) * randomLipConst (φ m ω) := by
    rw [hcomp]
    exact randomLipConst_comp_le (hlip m hm ω) (hlip n hn (θ^[m] ω))
  have hlog : Real.log (randomLipConst (φ (m + n) ω)) ≤
      Real.log (randomLipConst (φ n (θ^[m] ω)) * randomLipConst (φ m ω)) :=
    Real.log_le_log (hpos (m + n) (by omega) ω) hle
  rw [Real.log_mul (hpos n hn (θ^[m] ω)).ne' (hpos m hm ω).ne'] at hlog
  linarith

end KingmanConvergence

/-! ### Section 4: Furstenberg–Kesten Top Lyapunov Exponent -/

section FurstenbergKesten

variable {Ω 𝕜 V : Type*} [MeasurableSpace Ω] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Nontrivial V]

/-- Furstenberg–Kesten theorem for the top Lyapunov exponent of an ergodic continuous linear
equivalence cocycle `MeasureTheory.operatorCocycle θ A`: the top Lyapunov exponent `λ₁` satisfies
the integrable two-sided expectation bounds and equals the limit of `(∫ log ‖Φ(n, ω)‖) / n` as well
as the `μ`-a.e. and `L¹(μ)` limit of `(log ‖Φ(n, ω)‖) / n`. -/
theorem furstenbergKesten_topLyapunovExponent {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω → Ω} {A : Ω → V ≃L[𝕜] V} (hθ : Ergodic θ μ)
    (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ) :
    (- ∫ ω, Real.log ‖((A ω).symm : V →L[𝕜] V)‖ ∂μ ≤
        MeasureTheory.subadditiveConstant (MeasureTheory.logOperatorCocycle θ A) μ ∧
      MeasureTheory.subadditiveConstant (MeasureTheory.logOperatorCocycle θ A) μ ≤
        ∫ ω, Real.log ‖(A ω : V →L[𝕜] V)‖ ∂μ) ∧
    Tendsto (fun n : ℕ ↦ (∫ ω, Real.log ‖MeasureTheory.operatorCocycle θ A n ω‖ ∂μ) / (n : ℝ))
      atTop (𝓝 (MeasureTheory.subadditiveConstant (MeasureTheory.logOperatorCocycle θ A) μ)) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ Real.log ‖MeasureTheory.operatorCocycle θ A n ω‖ / (n : ℝ))
      atTop (𝓝 (MeasureTheory.subadditiveConstant (MeasureTheory.logOperatorCocycle θ A) μ))) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, |Real.log ‖MeasureTheory.operatorCocycle θ A n ω‖ / (n : ℝ) -
        MeasureTheory.subadditiveConstant (MeasureTheory.logOperatorCocycle θ A) μ| ∂μ)
      atTop (𝓝 0) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact hθ.toMeasurePreserving.neg_integral_log_symm_le_subadditiveConstant_logOperatorCocycle
      hA hint_A hint_symm
  · exact hθ.toMeasurePreserving.subadditiveConstant_logOperatorCocycle_le_integral_log
      hA hint_A hint_symm
  · simpa [MeasureTheory.logOperatorCocycle_def] using
      hθ.toMeasurePreserving.tendsto_integral_logOperatorCocycle_div hA hint_A hint_symm
  · simpa [MeasureTheory.logOperatorCocycle_def] using
      hθ.ae_tendsto_logOperatorCocycle_div_subadditiveConstant hA hint_A hint_symm
  · simpa [MeasureTheory.logOperatorCocycle_def] using
      hθ.tendsto_integral_abs_logOperatorCocycle_div_sub_subadditiveConstant hA hint_A hint_symm

/-- Exponential orbit decay under negative top Lyapunov exponent: if `λ₁ < 0`, then for `μ`-a.e.
`ω`, eventually `‖operatorCocycle θ A n ω v‖ ≤ exp ((λ₁ / 2) * n) * ‖v‖` uniformly in `v : V`. -/
theorem ae_eventually_norm_operatorCocycle_le_exp_of_topLyapunovExponent_neg
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω → Ω} {A : Ω → V ≃L[𝕜] V} (hθ : Ergodic θ μ)
    (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ)
    (hlam : MeasureTheory.subadditiveConstant (MeasureTheory.logOperatorCocycle θ A) μ < 0) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ v : V,
      ‖MeasureTheory.operatorCocycle θ A n ω v‖ ≤
        Real.exp ((MeasureTheory.subadditiveConstant (MeasureTheory.logOperatorCocycle θ A) μ / 2) *
          (n : ℝ)) * ‖v‖ := by
  set lam := MeasureTheory.subadditiveConstant (MeasureTheory.logOperatorCocycle θ A) μ
  have hae := (furstenbergKesten_topLyapunovExponent hθ hA hint_A hint_symm).2.2.1
  filter_upwards [hae] with ω hω
  have hev : ∀ᶠ n : ℕ in atTop,
      Real.log ‖MeasureTheory.operatorCocycle θ A n ω‖ / (n : ℝ) < lam / 2 :=
    hω.eventually (Iio_mem_nhds (by linarith : lam < lam / 2))
  filter_upwards [hev, eventually_ge_atTop 1] with n hlt hn1 v
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : Real.log ‖MeasureTheory.operatorCocycle θ A n ω‖ < (lam / 2) * (n : ℝ) :=
    (div_lt_iff₀ hn_pos).mp hlt
  have hop_le : ‖MeasureTheory.operatorCocycle θ A n ω‖ ≤ Real.exp ((lam / 2) * (n : ℝ)) := by
    calc ‖MeasureTheory.operatorCocycle θ A n ω‖
        = Real.exp (Real.log ‖MeasureTheory.operatorCocycle θ A n ω‖) :=
          (Real.exp_log (MeasureTheory.norm_operatorCocycle_pos θ A n ω)).symm
      _ ≤ Real.exp ((lam / 2) * (n : ℝ)) := Real.exp_le_exp.mpr hlog.le
  calc ‖MeasureTheory.operatorCocycle θ A n ω v‖
      ≤ ‖MeasureTheory.operatorCocycle θ A n ω‖ * ‖v‖ :=
        (MeasureTheory.operatorCocycle θ A n ω).le_opNorm v
    _ ≤ Real.exp ((lam / 2) * (n : ℝ)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hop_le (norm_nonneg v)

/-- Asymptotic stability under negative top Lyapunov exponent: if `λ₁ < 0`, then for `μ`-a.e. `ω`
and every `v : V`, `‖operatorCocycle θ A n ω v‖ → 0` as `n → ∞`. -/
theorem ae_tendsto_norm_operatorCocycle_zero_of_topLyapunovExponent_neg
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω → Ω} {A : Ω → V ≃L[𝕜] V} (hθ : Ergodic θ μ)
    (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ)
    (hlam : MeasureTheory.subadditiveConstant (MeasureTheory.logOperatorCocycle θ A) μ < 0) :
    ∀ᵐ ω ∂μ, ∀ v : V,
      Tendsto (fun n : ℕ ↦ ‖MeasureTheory.operatorCocycle θ A n ω v‖) atTop (𝓝 0) := by
  set lam := MeasureTheory.subadditiveConstant (MeasureTheory.logOperatorCocycle θ A) μ
  have hev := ae_eventually_norm_operatorCocycle_le_exp_of_topLyapunovExponent_neg
    hθ hA hint_A hint_symm hlam
  filter_upwards [hev] with ω hω v
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp ((lam / 2) * (n : ℝ)) * ‖v‖) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (lam / 2) * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_exp_atBot.comp hmul).mul_const ‖v‖
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp
  filter_upwards [hω] with n hn
  exact hn v

end FurstenbergKesten

section FurstenbergKestenWitnesses

/-- Positive top Lyapunov exponent witness: `expandingBoolLinearEquiv` over `Bool.not` with
`uniformBoolMeasure` satisfies the full Furstenberg–Kesten theorem with strictly positive exponent
`(log 2 + log 3) / 2 > 0`. -/
theorem furstenbergKesten_positive_witness :
    MeasureTheory.subadditiveConstant
        (MeasureTheory.logOperatorCocycle Bool.not MeasureTheory.expandingBoolLinearEquiv)
        MeasureTheory.uniformBoolMeasure = (Real.log 2 + Real.log 3) / 2 ∧
    0 < MeasureTheory.subadditiveConstant
        (MeasureTheory.logOperatorCocycle Bool.not MeasureTheory.expandingBoolLinearEquiv)
        MeasureTheory.uniformBoolMeasure ∧
    (∀ᵐ b ∂MeasureTheory.uniformBoolMeasure,
      Tendsto (fun n : ℕ ↦
          Real.log ‖MeasureTheory.operatorCocycle Bool.not
            MeasureTheory.expandingBoolLinearEquiv n b‖ / (n : ℝ))
        atTop (𝓝 ((Real.log 2 + Real.log 3) / 2))) :=
  ⟨MeasureTheory.subadditiveConstant_expandingBoolLinearEquiv,
   MeasureTheory.subadditiveConstant_expandingBoolLinearEquiv_pos,
   MeasureTheory.ae_tendsto_expandingBoolLinearEquiv_div⟩

/-- Negative top Lyapunov exponent witness: `contractingBoolLinearEquiv` over `Bool.not` with
`uniformBoolMeasure` has strictly negative top Lyapunov exponent `-(log 2 + log 3) / 2 < 0` and
exhibits a.e. asymptotic orbit decay to `0` for every vector `v : ℝ`. -/
theorem furstenbergKesten_negative_witness :
    MeasureTheory.subadditiveConstant
        (MeasureTheory.logOperatorCocycle Bool.not MeasureTheory.contractingBoolLinearEquiv)
        MeasureTheory.uniformBoolMeasure = -(Real.log 2 + Real.log 3) / 2 ∧
    MeasureTheory.subadditiveConstant
        (MeasureTheory.logOperatorCocycle Bool.not MeasureTheory.contractingBoolLinearEquiv)
        MeasureTheory.uniformBoolMeasure < 0 ∧
    (∀ᵐ b ∂MeasureTheory.uniformBoolMeasure, ∀ v : ℝ,
      Tendsto (fun n : ℕ ↦
          ‖MeasureTheory.operatorCocycle Bool.not
            MeasureTheory.contractingBoolLinearEquiv n b v‖)
        atTop (𝓝 0)) := by
  refine ⟨MeasureTheory.subadditiveConstant_contractingBoolLinearEquiv,
    MeasureTheory.subadditiveConstant_contractingBoolLinearEquiv_neg, ?_⟩
  exact ae_tendsto_norm_operatorCocycle_zero_of_topLyapunovExponent_neg
    MeasureTheory.ergodic_not_uniformBoolMeasure
    continuous_of_discreteTopology.aestronglyMeasurable
    Integrable.of_finite Integrable.of_finite
    MeasureTheory.subadditiveConstant_contractingBoolLinearEquiv_neg

end FurstenbergKestenWitnesses

end Dynamics.NonautonomousRandom

end
