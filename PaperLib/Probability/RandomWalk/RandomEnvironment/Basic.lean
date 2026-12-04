module

public import PaperLib.Probability.RandomWalk.LatticeWalk.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.StrongLaw

/-!
# Nearest-Neighbor Random Walks in Random Environments: Core Model and Homogeneous Limit Law

Canonical foundation for discrete-time nearest-neighbor random walks in random environments (RWRE)
on $\mathbb{Z}^d$ (`Site d = Fin d → ℤ`): lattice step vectors and Euclidean embedding, local and
full environments, quenched transition kernel and path law, annealed path law, measurable quenched
velocity selector $V(\omega)$, standard Lean axioms homogeneous strong law of large numbers, and
deterministic
ballistic and oscillating counterexample environments on $\mathbb{Z}^2$.

## Main declarations

- `ProbabilityTheory.RWRE.Site`, `ProbabilityTheory.RWRE.Step`, `ProbabilityTheory.RWRE.stepVec`,
  `ProbabilityTheory.RWRE.latticeToEuclidean`, `ProbabilityTheory.RWRE.isEmpty_step_zero`,
  `ProbabilityTheory.RWRE.isEmpty_localEnv_zero`, `ProbabilityTheory.RWRE.neZero_of_localEnv`,
  `ProbabilityTheory.RWRE.neZero_of_measure_localEnv`,
  `ProbabilityTheory.RWRE.not_exists_isProbabilityMeasure_localEnv_zero`
- `ProbabilityTheory.RWRE.LocalEnv`, `ProbabilityTheory.RWRE.Env`,
  `ProbabilityTheory.RWRE.instMeasurableSingletonClassLocalEnv`, `ProbabilityTheory.RWRE.meanStep`,
  `ProbabilityTheory.RWRE.diracStep`, `ProbabilityTheory.RWRE.stepLaw`,
  `ProbabilityTheory.RWRE.integrable_latticeToEuclidean_stepLaw`,
  `ProbabilityTheory.RWRE.integral_latticeToEuclidean_stepLaw`
- `ProbabilityTheory.RWRE.rwreKernel`, `ProbabilityTheory.RWRE.quenchedPathLaw`,
  `ProbabilityTheory.RWRE.measurable_quenchedPathLaw`, `ProbabilityTheory.RWRE.annealedPathLaw`,
  `ProbabilityTheory.RWRE.annealedPathLaw_ae_iff`,
  `ProbabilityTheory.RWRE.measurableSet_ae_quenchedPathLaw`
- `ProbabilityTheory.RWRE.HasLimitingVelocity`,
  `ProbabilityTheory.RWRE.HasPathwiseLimitingVelocity`,
  `ProbabilityTheory.RWRE.hasPathwiseLimitingVelocity_iff_annealed`,
  `ProbabilityTheory.RWRE.HasQuenchedVelocity`, `ProbabilityTheory.RWRE.quenchedVelocity`,
  `ProbabilityTheory.RWRE.measurable_quenchedVelocity`,
  `ProbabilityTheory.RWRE.quenchedVelocity_eq_of_ae_hasLimitingVelocity`,
  `ProbabilityTheory.RWRE.HasDeterministicQuenchedVelocity`,
  `ProbabilityTheory.RWRE.HasDeterministicAnnealedVelocity`,
  `ProbabilityTheory.RWRE.hasDeterministicAnnealedVelocity_iff_quenched`
- `ProbabilityTheory.RWRE.rwreKernel_const`,
  `ProbabilityTheory.RWRE.ae_hasLimitingVelocity_quenchedPathLaw_const`,
  `ProbabilityTheory.RWRE.hasDeterministicQuenchedVelocity_infinitePi_dirac`,
  `ProbabilityTheory.RWRE.hasQuenchedVelocity_infinitePi_dirac`,
  `ProbabilityTheory.RWRE.hasPathwiseLimitingVelocity_infinitePi_dirac`
- `ProbabilityTheory.RWRE.detOrbit`, `ProbabilityTheory.RWRE.detEnv`,
  `ProbabilityTheory.RWRE.quenchedPathLaw_detEnv`, `ProbabilityTheory.RWRE.oscEnv`,
  `ProbabilityTheory.RWRE.hasDeterministicQuenchedVelocity_dirac_const`,
  `ProbabilityTheory.RWRE.not_hasPathwiseLimitingVelocity_oscEnv`,
  `ProbabilityTheory.RWRE.not_hasQuenchedVelocity_oscEnv`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset Topology

namespace ProbabilityTheory.RWRE

/-! ### 1. Lattice Sites, Nearest-Neighbor Steps, and Euclidean Embedding -/

section Lattice

/-- A site of the $d$-dimensional integer lattice $\mathbb{Z}^d$. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Index set of the $2d$ nearest-neighbor steps $\pm e_i$ on $\mathbb{Z}^d$ (`true` for $+e_i$,
`false` for $-e_i$). -/
abbrev Step (d : ℕ) := Fin d × Bool

/-- In dimension $d = 0$, the nearest-neighbor step index set `Step 0` is empty. -/
instance isEmpty_step_zero : IsEmpty (Step 0) := inferInstance

/-- Nearest-neighbor step vector in $\mathbb{Z}^d$ associated to `e : Step d`. -/
def stepVec (d : ℕ) (e : Step d) : Site d := PaperLib.ProbabilityTheory.latticeSignedBasis d e

/-- Definitional expansion of `stepVec`. -/
theorem stepVec_def (d : ℕ) (e : Step d) :
    stepVec d e = PaperLib.ProbabilityTheory.latticeSignedBasis d e := (rfl)

/-- Coordinate evaluation of `stepVec d e` at `j : Fin d`. -/
@[simp, grind =] theorem stepVec_apply (d : ℕ) (e : Step d) (j : Fin d) :
    stepVec d e j = if j = e.1 then (if e.2 then 1 else -1) else 0 :=
  PaperLib.ProbabilityTheory.latticeSignedBasis_apply d e j

/-- Positive step vector `stepVec d (i, true) = Pi.single i 1`. -/
@[simp, grind =] theorem stepVec_true (d : ℕ) (i : Fin d) : stepVec d (i, true) = Pi.single i 1 :=
  PaperLib.ProbabilityTheory.latticeSignedBasis_true d i

/-- Negative step vector `stepVec d (i, false) = -Pi.single i 1`. -/
@[simp, grind =] theorem stepVec_false (d : ℕ) (i : Fin d) :
    stepVec d (i, false) = -Pi.single i 1 :=
  PaperLib.ProbabilityTheory.latticeSignedBasis_false d i

/-- Negating a step vector flips its sign bit. -/
@[simp, grind =] theorem neg_stepVec (d : ℕ) (e : Step d) : -stepVec d e = stepVec d (e.1, !e.2) :=
  PaperLib.ProbabilityTheory.neg_latticeSignedBasis d e

/-- Distinct step indices correspond to distinct lattice step vectors. -/
theorem stepVec_injective (d : ℕ) : Function.Injective (stepVec d) :=
  PaperLib.ProbabilityTheory.latticeSignedBasis_injective d

/-- Every nearest-neighbor step vector is nonzero. -/
theorem stepVec_ne_zero (d : ℕ) (e : Step d) : stepVec d e ≠ 0 := fun h ↦ by
  have hcoord := congrFun h e.1; cases hb : e.2 <;> simp [hb] at hcoord

/-- Canonical embedding of $\mathbb{Z}^d$ into `EuclideanSpace ℝ (Fin d)`. -/
def latticeToEuclidean (d : ℕ) (x : Site d) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (x i : ℝ))

/-- Definitional expansion of `latticeToEuclidean`. -/
theorem latticeToEuclidean_def (d : ℕ) (x : Site d) :
    latticeToEuclidean d x = (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (x i : ℝ)) := (rfl)

/-- Coordinate evaluation of `latticeToEuclidean d x`. -/
@[simp, grind =] theorem latticeToEuclidean_apply (d : ℕ) (x : Site d) (i : Fin d) :
    latticeToEuclidean d x i = (x i : ℝ) := (rfl)

/-- The Euclidean embedding maps `0 ∈ ℤ^d` to `0`. -/
@[simp] theorem latticeToEuclidean_zero (d : ℕ) : latticeToEuclidean d 0 = 0 := by ext i; simp

/-- The Euclidean embedding preserves addition. -/
@[simp] theorem latticeToEuclidean_add (d : ℕ) (x y : Site d) :
    latticeToEuclidean d (x + y) = latticeToEuclidean d x + latticeToEuclidean d y := by ext i; simp

/-- The Euclidean embedding preserves subtraction. -/
@[simp] theorem latticeToEuclidean_sub (d : ℕ) (x y : Site d) :
    latticeToEuclidean d (x - y) = latticeToEuclidean d x - latticeToEuclidean d y := by ext i; simp

/-- The Euclidean embedding preserves negation. -/
@[simp] theorem latticeToEuclidean_neg (d : ℕ) (x : Site d) :
    latticeToEuclidean d (-x) = -latticeToEuclidean d x := by ext i; simp

/-- The Euclidean embedding preserves integer scalar multiplication. -/
theorem latticeToEuclidean_zsmul (d : ℕ) (k : ℤ) (x : Site d) :
    latticeToEuclidean d (k • x) = k • latticeToEuclidean d x := by ext i; simp

/-- The Euclidean embedding preserves natural-number scalar multiplication. -/
theorem latticeToEuclidean_nsmul (d : ℕ) (n : ℕ) (x : Site d) :
    latticeToEuclidean d (n • x) = n • latticeToEuclidean d x := by ext i; simp

/-- The Euclidean embedding preserves finite sums. -/
theorem latticeToEuclidean_sum {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → Site d) :
    latticeToEuclidean d (∑ i ∈ s, f i) = ∑ i ∈ s, latticeToEuclidean d (f i) := by
  ext j; simp [Finset.sum_apply]

/-- Every nearest-neighbor step vector has Euclidean norm `1`. -/
@[simp] theorem norm_latticeToEuclidean_stepVec (d : ℕ) (e : Step d) :
    ‖latticeToEuclidean d (stepVec d e)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖latticeToEuclidean d (stepVec d e) i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single e.1]
    · cases hb : e.2 <;> simp [hb]
    · intro i _ hi; simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ e.1) hmem
  rw [hsum, Real.sqrt_one]

/-- The lattice-to-Euclidean embedding is measurable. -/
@[fun_prop] theorem measurable_latticeToEuclidean (d : ℕ) : Measurable (latticeToEuclidean d) :=
  Measurable.of_discrete

/-- The lattice-to-Euclidean embedding is injective. -/
theorem latticeToEuclidean_injective (d : ℕ) : Function.Injective (latticeToEuclidean d) :=
  fun _ _ hxy ↦ funext fun i ↦ Int.cast_injective (congrArg (fun v ↦ v i) hxy)

end Lattice

/-! ### 2. Local Environments, Full Environments, Mean Drift, and Step Law -/

section LocalEnv

/-- A local environment at a lattice site: a probability measure on `Step d`. -/
abbrev LocalEnv (d : ℕ) := ProbabilityMeasure (Step d)

/-- A full RWRE environment assigning a local transition law to every site of $\mathbb{Z}^d$. -/
abbrev Env (d : ℕ) := Site d → LocalEnv d

/-- In dimension $d = 0$, no probability measure on `Step 0` exists, so `LocalEnv 0` is empty. -/
instance isEmpty_localEnv_zero : IsEmpty (LocalEnv 0) :=
  ⟨fun μ ↦ by
    have huniv : (μ : Measure (Step 0)) Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at huniv
    exact zero_ne_one huniv⟩

/-- Any inhabitant `μ : LocalEnv d` forces $d \neq 0$. -/
theorem neZero_of_localEnv {d : ℕ} (μ : LocalEnv d) : NeZero d :=
  ⟨fun hd ↦ isEmptyElim (hd ▸ μ : LocalEnv 0)⟩

/-- Any probability measure on `LocalEnv d` forces $d \neq 0$. -/
theorem neZero_of_measure_localEnv {d : ℕ} (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] :
    NeZero d := by
  have hne : (Set.univ : Set (LocalEnv d)).Nonempty := by
    by_contra hemp
    have h0 : ν Set.univ = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty]
    exact one_ne_zero (measure_univ.symm.trans h0)
  exact neZero_of_localEnv hne.some

/-- There is no probability measure on `LocalEnv 0`. -/
theorem not_exists_isProbabilityMeasure_localEnv_zero (ν : Measure (LocalEnv 0)) :
    ¬ IsProbabilityMeasure ν := fun h ↦ (@neZero_of_measure_localEnv 0 ν h).out rfl

variable {d : ℕ}

/-- Every singleton `{μ₀}` in `LocalEnv d` is measurable in the Giry measurable space. -/
instance instMeasurableSingletonClassLocalEnv : MeasurableSingletonClass (LocalEnv d) :=
  ⟨fun μ₀ ↦ by
    have hset : ({μ₀} : Set (LocalEnv d)) =
        ⋂ e : Step d,
          {μ : LocalEnv d | (μ : Measure (Step d)) {e} = (μ₀ : Measure (Step d)) {e}} := by
      ext μ; simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h e ↦ h ▸ rfl,
        fun h ↦ ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton h)⟩
    rw [hset]; refine MeasurableSet.iInter fun e ↦ ?_
    exact ((Measure.measurable_coe (measurableSet_singleton e)).comp measurable_subtype_coe)
      (measurableSet_singleton _)⟩

/-- The local mean drift vector $m(\mu) = \sum_e \mu(\{e\}) e$ in `EuclideanSpace ℝ (Fin d)`. -/
def meanStep (μ : LocalEnv d) : EuclideanSpace ℝ (Fin d) :=
  ∑ e : Step d, ((μ : Measure (Step d)).real {e}) • latticeToEuclidean d (stepVec d e)

/-- Definitional expansion of `meanStep`. -/
theorem meanStep_def (μ : LocalEnv d) :
    meanStep μ =
      ∑ e : Step d, ((μ : Measure (Step d)).real {e}) • latticeToEuclidean d (stepVec d e) := (rfl)

/-- The local mean drift equals the Bochner integral of the embedded step vector under `μ`. -/
theorem meanStep_eq_integral (μ : LocalEnv d) :
    meanStep μ = ∫ e, latticeToEuclidean d (stepVec d e) ∂(μ : Measure (Step d)) := by
  rw [integral_fintype (Integrable.of_finite), meanStep_def]

/-- The Euclidean norm of any local mean drift vector is at most `1`. -/
theorem norm_meanStep_le_one (μ : LocalEnv d) : ‖meanStep μ‖ ≤ 1 := by
  rw [meanStep_def]
  calc ‖∑ e : Step d, ((μ : Measure (Step d)).real {e}) • latticeToEuclidean d (stepVec d e)‖
      ≤ ∑ e : Step d, ‖((μ : Measure (Step d)).real {e}) • latticeToEuclidean d (stepVec d e)‖ :=
        norm_sum_le _ _
    _ = ∑ e : Step d, (μ : Measure (Step d)).real {e} := Finset.sum_congr rfl fun e _ ↦ by
        rw [norm_smul, norm_latticeToEuclidean_stepVec, mul_one, Real.norm_eq_abs,
          abs_of_nonneg measureReal_nonneg]
    _ = (∑ e : Step d, (μ : Measure (Step d)) {e}).toReal := by
        rw [ENNReal.toReal_sum fun e _ ↦ measure_ne_top _ _]; rfl
    _ = 1 := by simp [sum_measure_singleton]

/-- Linearity of `meanStep` under convex combinations of local environments. -/
theorem meanStep_convexComb {a b : ℝ≥0∞} (hab : a + b = 1) (μ₁ μ₂ : LocalEnv d) :
    meanStep (ProbabilityMeasure.convexComb hab μ₁ μ₂) =
      a.toReal • meanStep μ₁ + b.toReal • meanStep μ₂ := by
  have ha : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  simp only [meanStep_def, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hreal : ((ProbabilityMeasure.convexComb hab μ₁ μ₂ : Measure (Step d)).real {e}) =
      a.toReal * (μ₁ : Measure (Step d)).real {e} +
        b.toReal * (μ₂ : Measure (Step d)).real {e} := by
    rw [Measure.real, ProbabilityMeasure.toMeasure_convexComb, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ha (measure_ne_top _ _))
        (ENNReal.mul_ne_top hb (measure_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_mul]; rfl
  rw [hreal, add_smul, mul_smul, mul_smul]

/-- Point-mass local environment stepping deterministically in direction `e : Step d`. -/
def diracStep (e : Step d) : LocalEnv d := ⟨Measure.dirac e, inferInstance⟩

/-- Definitional expansion of `diracStep`. -/
theorem diracStep_def (e : Step d) : diracStep e = ⟨Measure.dirac e, inferInstance⟩ := (rfl)

/-- The underlying measure of `diracStep e` is `Measure.dirac e`. -/
@[simp] theorem toMeasure_diracStep (e : Step d) :
    (diracStep e : Measure (Step d)) = Measure.dirac e := (rfl)

/-- The mean drift of `diracStep e` is the embedded step vector `e`. -/
@[simp] theorem meanStep_diracStep (e : Step d) :
    meanStep (diracStep e) = latticeToEuclidean d (stepVec d e) := by
  rw [meanStep_def, Finset.sum_eq_single e]
  · simp [Measure.real]
  · intro e' _ he'
    simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (show e ∉ ({e'} : Set (Step d)) from Ne.symm he')]
  · intro hmem; exact absurd (Finset.mem_univ e) hmem

/-- The step distribution on $\mathbb{Z}^d$ obtained by pushing a local environment `μ` forward
along `stepVec d`. -/
def stepLaw (μ : LocalEnv d) : Measure (Site d) := (μ : Measure (Step d)).map (stepVec d)

/-- Definitional expansion of `stepLaw`. -/
theorem stepLaw_def (μ : LocalEnv d) : stepLaw μ = (μ : Measure (Step d)).map (stepVec d) := (rfl)

/-- `stepLaw μ` is a probability measure on `Site d`. -/
instance instIsProbabilityMeasureStepLaw (μ : LocalEnv d) :
    IsProbabilityMeasure (stepLaw μ) := by rw [stepLaw_def]; infer_instance

/-- `stepLaw μ` assigns mass `μ {e}` to the nearest-neighbor step vector `stepVec d e`. -/
@[simp] theorem stepLaw_apply_stepVec (μ : LocalEnv d) (e : Step d) :
    stepLaw μ {stepVec d e} = (μ : Measure (Step d)) {e} := by
  rw [stepLaw_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hpre : stepVec d ⁻¹' {stepVec d e} = {e} := by
    ext e'; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ stepVec_injective d h, fun h ↦ h ▸ rfl⟩
  rw [hpre]

/-- `stepLaw μ` assigns mass `0` to any lattice vector that is not a nearest-neighbor step. -/
theorem stepLaw_apply_singleton_eq_zero_of_not_step (μ : LocalEnv d) {z : Site d}
    (h : ∀ e : Step d, stepVec d e ≠ z) : stepLaw μ {z} = 0 := by
  rw [stepLaw_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hpre : stepVec d ⁻¹' {z} = ∅ := by ext e; simp [h e]
  simp [hpre]

/-- The Euclidean embedding `latticeToEuclidean d` is integrable under `stepLaw μ`. -/
theorem integrable_latticeToEuclidean_stepLaw (μ : LocalEnv d) :
    Integrable (latticeToEuclidean d) (stepLaw μ) := by
  rw [stepLaw_def, integrable_map_measure (measurable_latticeToEuclidean d).aestronglyMeasurable
    Measurable.of_discrete.aemeasurable]; exact Integrable.of_finite

/-- The Bochner integral of `latticeToEuclidean d` under `stepLaw μ` equals `meanStep μ`. -/
theorem integral_latticeToEuclidean_stepLaw (μ : LocalEnv d) :
    ∫ x, latticeToEuclidean d x ∂stepLaw μ = meanStep μ := by
  rw [stepLaw_def, integral_map Measurable.of_discrete.aemeasurable
    (measurable_latticeToEuclidean d).aestronglyMeasurable, ← meanStep_eq_integral]

end LocalEnv

/-! ### 3. Quenched RWRE Markov Kernel, Quenched Path Law, and Annealed Path Law -/

section QuenchedAndAnnealed

variable {d : ℕ}

/-- The quenched one-step RWRE Markov transition kernel on $\mathbb{Z}^d$ associated to an
environment `ω`. -/
def rwreKernel (ω : Env d) : Kernel (Site d) (Site d) :=
  Kernel.ofFunOfCountable fun x ↦ (ω x : Measure (Step d)).map (fun e ↦ x + stepVec d e)

/-- Definitional expansion of `rwreKernel`. -/
theorem rwreKernel_def (ω : Env d) : rwreKernel ω =
    Kernel.ofFunOfCountable fun x ↦ (ω x : Measure (Step d)).map (fun e ↦ x + stepVec d e) := (rfl)

/-- Evaluation of `rwreKernel ω` at a site `x`. -/
@[simp] theorem rwreKernel_apply (ω : Env d) (x : Site d) :
    rwreKernel ω x = (ω x : Measure (Step d)).map (fun e ↦ x + stepVec d e) := (rfl)

/-- `rwreKernel ω` is a Markov kernel for every environment `ω`. -/
instance instIsMarkovKernelRwreKernel (ω : Env d) : IsMarkovKernel (rwreKernel ω) where
  isProbabilityMeasure x := by rw [rwreKernel_apply]; infer_instance

/-- Evaluating `stepLaw (ω x)` on `{y - x}` recovers the quenched transition probability
`rwreKernel ω x {y}`. -/
theorem stepLaw_apply_singleton_eq_rwreKernel (ω : Env d) (x y : Site d) :
    stepLaw (ω x) {y - x} = rwreKernel ω x {y} := by
  rw [stepLaw_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    rwreKernel_apply, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  congr 1; ext e; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact eq_sub_iff_add_eq'

/-- Singleton transition probability of `rwreKernel ω` from `x` to `y`. -/
theorem rwreKernel_apply_singleton (ω : Env d) (x y : Site d) :
    rwreKernel ω x {y} =
      ∑ e : Step d, if x + stepVec d e = y then (ω x : Measure (Step d)) {e} else 0 := by
  classical
  rw [rwreKernel_apply, Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)]
  have hpre : ((fun e : Step d ↦ x + stepVec d e) ⁻¹' {y}) =
      ↑(Finset.univ.filter fun e : Step d ↦ x + stepVec d e = y) := by ext e; simp
  rw [hpre, ← sum_measure_singleton, Finset.sum_filter]

/-- Transition probability from `x` to the nearest neighbor `x + stepVec d e`. -/
theorem rwreKernel_apply_add_stepVec (ω : Env d) (x : Site d) (e : Step d) :
    rwreKernel ω x {x + stepVec d e} = (ω x : Measure (Step d)) {e} := by
  rw [rwreKernel_apply_singleton, Finset.sum_eq_single e]
  · simp
  · intro e' _ he'
    simp [show x + stepVec d e' ≠ x + stepVec d e from
      fun h ↦ he' (stepVec_injective d (add_left_cancel h))]
  · intro hmem; exact absurd (Finset.mem_univ e) hmem

/-- Transition probability from `x` to any site `y` that is not a nearest neighbor of `x` is `0`. -/
theorem rwreKernel_apply_singleton_eq_zero_of_not_step (ω : Env d) {x y : Site d}
    (h : ∀ e : Step d, x + stepVec d e ≠ y) : rwreKernel ω x {y} = 0 := by
  rw [rwreKernel_apply_singleton]; exact Finset.sum_eq_zero fun e _ ↦ by simp [h e]

/-- The quenched path law $P^\omega$ of the RWRE started at the origin $0 \in \mathbb{Z}^d$. -/
def quenchedPathLaw (ω : Env d) : Measure (ℕ → Site d) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac (0 : Site d)) (rwreKernel ω)

/-- Definitional expansion of `quenchedPathLaw`. -/
theorem quenchedPathLaw_def (ω : Env d) :
    quenchedPathLaw ω =
      TauCeti.Probability.markovChainLaw (Measure.dirac (0 : Site d)) (rwreKernel ω) := (rfl)

/-- The quenched path law `quenchedPathLaw ω` is a probability measure. -/
instance instIsProbabilityMeasureQuenchedPathLaw (ω : Env d) :
    IsProbabilityMeasure (quenchedPathLaw ω) := by rw [quenchedPathLaw_def]; infer_instance

/-- Finite-dimensional cylinder singleton mass under `quenchedPathLaw ω`. -/
theorem quenchedPathLaw_prefixLaw_singleton (ω : Env d) (n : ℕ) (w : Fin (n + 1) → Site d) :
    TauCeti.Probability.prefixLaw (quenchedPathLaw ω) (fun i x ↦ x i) (n + 1) {w} =
      Measure.dirac (0 : Site d) {w 0} * ∏ i : Fin n, rwreKernel ω (w i.castSucc) {w i.succ} := by
  rw [quenchedPathLaw_def]
  exact Measure.markovChainLaw_prefixLaw_singleton (Measure.dirac (0 : Site d)) (rwreKernel ω) n w

private theorem measurable_rwreKernel_apply_singleton (x y : Site d) :
    Measurable fun ω : Env d ↦ rwreKernel ω x {y} := by
  classical
  simp_rw [rwreKernel_apply_singleton]
  refine Finset.measurable_sum Finset.univ fun e _ ↦ ?_
  by_cases hxy : x + stepVec d e = y
  · simp only [hxy, ↓reduceIte]
    exact ((Measure.measurable_coe (measurableSet_singleton e)).comp measurable_subtype_coe).comp
      (measurable_pi_apply x)
  · simp only [hxy, ↓reduceIte]; exact measurable_const

/-- The quenched path law `ω ↦ quenchedPathLaw ω` is measurable. -/
@[fun_prop] theorem measurable_quenchedPathLaw : Measurable (quenchedPathLaw (d := d)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
  rintro s hs
  obtain ⟨J, S, -, rfl⟩ := (mem_measurableCylinders s).mp hs
  set n : ℕ := J.sup id
  have hJ : ∀ i ∈ J, i < n + 1 := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let proj : (ℕ → Site d) → (Fin (n + 1) → Site d) := fun x i ↦ x i.1
  let T : Set (Fin (n + 1) → Site d) := (fun w (i : J) ↦ w ⟨i.1, hJ i.1 i.2⟩) ⁻¹' S
  have hcyl : cylinder J S = proj ⁻¹' T := by ext x; rfl
  have hproj_meas : Measurable proj := measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
  have hformula : ∀ ω : Env d, quenchedPathLaw ω (cylinder J S) =
      ∑' w : T, Measure.dirac (0 : Site d) {w.1 0} *
        ∏ i : Fin n, rwreKernel ω (w.1 i.castSucc) {w.1 i.succ} := fun ω ↦ by
    rw [hcyl, ← tsum_measure_preimage_singleton (Set.to_countable T)
      (fun w _ ↦ hproj_meas (measurableSet_singleton w))]
    refine tsum_congr fun w ↦ ?_
    rw [← Measure.map_apply hproj_meas (measurableSet_singleton w.1)]
    have hpref := quenchedPathLaw_prefixLaw_singleton ω n w.1
    rwa [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def] at hpref
  simp_rw [hformula]
  refine Measurable.tsum fun w ↦ Measurable.const_mul ?_ _
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    measurable_rwreKernel_apply_singleton (w.1 i.castSucc) (w.1 i.succ)

/-- For a measurable path predicate `P`, the set of environments `ω` where `P` holds
`quenchedPathLaw ω`-almost everywhere is measurable. -/
theorem measurableSet_ae_quenchedPathLaw {P : (ℕ → Site d) → Prop} (hP : MeasurableSet {x | P x}) :
    MeasurableSet {ω : Env d | ∀ᵐ x ∂quenchedPathLaw ω, P x} := by
  have hset : {ω : Env d | ∀ᵐ x ∂quenchedPathLaw ω, P x} =
      (fun ω : Env d ↦ quenchedPathLaw ω {x | ¬ P x}) ⁻¹' {0} := by ext ω; simp [ae_iff]
  rw [hset]
  exact ((Measure.measurable_coe hP.compl).comp measurable_quenchedPathLaw)
    (measurableSet_singleton 0)

/-- The annealed path law $P$ obtained by integrating `quenchedPathLaw` against `Q`. -/
def annealedPathLaw (Q : Measure (Env d)) : Measure (ℕ → Site d) := Q.bind quenchedPathLaw

/-- Definitional expansion of `annealedPathLaw`. -/
theorem annealedPathLaw_def (Q : Measure (Env d)) :
    annealedPathLaw Q = Q.bind quenchedPathLaw := (rfl)

/-- The annealed path law is a probability measure whenever `Q` is. -/
instance instIsProbabilityMeasureAnnealedPathLaw (Q : Measure (Env d)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (annealedPathLaw Q) := by
  rw [annealedPathLaw_def]
  exact isProbabilityMeasure_bind measurable_quenchedPathLaw.aemeasurable
    (Eventually.of_forall fun _ ↦ inferInstance)

/-- Measure of a measurable path event under the annealed path law. -/
theorem annealedPathLaw_apply (Q : Measure (Env d)) {s : Set (ℕ → Site d)} (hs : MeasurableSet s) :
    annealedPathLaw Q s = ∫⁻ ω, quenchedPathLaw ω s ∂Q := by
  rw [annealedPathLaw_def, Measure.bind_apply hs measurable_quenchedPathLaw.aemeasurable]

/-- For a measurable path predicate `P`, holding a.s. under `annealedPathLaw Q` is equivalent to
holding quenched a.s. for `Q`-a.e. environment. -/
theorem annealedPathLaw_ae_iff (Q : Measure (Env d)) {P : (ℕ → Site d) → Prop}
    (hP : MeasurableSet {x | P x}) :
    (∀ᵐ x ∂annealedPathLaw Q, P x) ↔ ∀ᵐ ω ∂Q, ∀ᵐ x ∂quenchedPathLaw ω, P x := by
  have hc : MeasurableSet {x : ℕ → Site d | ¬ P x} := hP.compl
  have hm : Measurable fun ω : Env d ↦ quenchedPathLaw ω {x : ℕ → Site d | ¬ P x} :=
    (Measure.measurable_coe hc).comp measurable_quenchedPathLaw
  rw [ae_iff, annealedPathLaw_apply Q hc, lintegral_eq_zero_iff hm]
  exact Filter.eventually_congr (Eventually.of_forall fun _ ↦ by simp [ae_iff])

end QuenchedAndAnnealed

/-! ### 4. Limiting Velocity Predicates and Measurability -/

section VelocityPredicates

variable {d : ℕ}

/-- A lattice trajectory `x : ℕ → Site d` has limiting velocity `v ∈ ℝ^d` when
`n⁻¹ • latticeToEuclidean d (x n) → v` as `n → ∞`. -/
def HasLimitingVelocity (x : ℕ → Site d) (v : EuclideanSpace ℝ (Fin d)) : Prop :=
  Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • latticeToEuclidean d (x n)) atTop (𝓝 v)

/-- Unfolding characterization of `HasLimitingVelocity`. -/
theorem hasLimitingVelocity_iff (x : ℕ → Site d) (v : EuclideanSpace ℝ (Fin d)) :
    HasLimitingVelocity x v ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • latticeToEuclidean d (x n)) atTop (𝓝 v) := Iff.rfl

/-- Uniqueness of the limiting velocity of a trajectory. -/
theorem HasLimitingVelocity.unique {x : ℕ → Site d} {v₁ v₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : HasLimitingVelocity x v₁) (h₂ : HasLimitingVelocity x v₂) : v₁ = v₂ :=
  tendsto_nhds_unique h₁ h₂

/-- The event that a lattice trajectory has limiting velocity `v` is measurable on path space. -/
theorem measurableSet_hasLimitingVelocity (v : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet {x : ℕ → Site d | HasLimitingVelocity x v} := by
  have hset : {x : ℕ → Site d | HasLimitingVelocity x v} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {x : ℕ → Site d | dist ((n : ℝ)⁻¹ • latticeToEuclidean d (x n)) v < ((k : ℝ) + 1)⁻¹} := by
    ext x
    simp only [Set.mem_ofPred_eq, hasLimitingVelocity_iff, Metric.tendsto_atTop, Set.mem_iInter,
      Set.mem_iUnion]
    refine ⟨fun h k ↦ h ((k : ℝ) + 1)⁻¹ (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn ↦ (hN n hn).trans (by simpa only [one_div] using hk)⟩
  rw [hset]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hstep : Measurable fun x : ℕ → Site d ↦ (n : ℝ)⁻¹ • latticeToEuclidean d (x n) :=
    ((measurable_latticeToEuclidean d).comp (measurable_pi_apply n)).const_smul (n : ℝ)⁻¹
  exact ((continuous_id.dist continuous_const).measurable.comp hstep) measurableSet_Iio

/-- The event that a lattice trajectory has some limiting velocity in `EuclideanSpace ℝ (Fin d)` is
measurable on path space. -/
theorem measurableSet_exists_hasLimitingVelocity :
    MeasurableSet {x : ℕ → Site d | ∃ v : EuclideanSpace ℝ (Fin d), HasLimitingVelocity x v} := by
  have hset : {x : ℕ → Site d | ∃ v : EuclideanSpace ℝ (Fin d), HasLimitingVelocity x v} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ (_ : N ≤ m), ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {x : ℕ → Site d | dist ((m : ℝ)⁻¹ • latticeToEuclidean d (x m))
          ((n : ℝ)⁻¹ • latticeToEuclidean d (x n)) < ((k : ℝ) + 1)⁻¹} := by
    ext x; simp only [Set.mem_ofPred_eq, hasLimitingVelocity_iff, Set.mem_iInter, Set.mem_iUnion]
    have hcauchy : (∃ v : EuclideanSpace ℝ (Fin d),
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • latticeToEuclidean d (x n)) atTop (𝓝 v)) ↔
        CauchySeq (fun n : ℕ ↦ (n : ℝ)⁻¹ • latticeToEuclidean d (x n)) :=
      ⟨fun ⟨_, hv⟩ ↦ hv.cauchySeq, cauchySeq_tendsto_of_complete⟩
    rw [hcauchy, Metric.cauchySeq_iff]
    refine ⟨fun h k ↦ h ((k : ℝ) + 1)⁻¹ (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans (by simpa only [one_div] using hk)⟩
  rw [hset]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hm : Measurable fun x : ℕ → Site d ↦ (m : ℝ)⁻¹ • latticeToEuclidean d (x m) :=
    ((measurable_latticeToEuclidean d).comp (measurable_pi_apply m)).const_smul (m : ℝ)⁻¹
  have hn : Measurable fun x : ℕ → Site d ↦ (n : ℝ)⁻¹ • latticeToEuclidean d (x n) :=
    ((measurable_latticeToEuclidean d).comp (measurable_pi_apply n)).const_smul (n : ℝ)⁻¹
  exact (hm.dist hn) measurableSet_Iio

/-- Pathwise existence of a limiting velocity under `Q`: for `Q`-almost every environment `ω` and
`quenchedPathLaw ω`-almost every trajectory `x`, `n⁻¹ • x n` converges in `ℝ^d` to some (possibly
trajectory- and environment-dependent) vector `v`. -/
def HasPathwiseLimitingVelocity (Q : Measure (Env d)) : Prop :=
  ∀ᵐ ω ∂Q, ∀ᵐ x ∂quenchedPathLaw ω, ∃ v : EuclideanSpace ℝ (Fin d), HasLimitingVelocity x v

/-- Unfolding characterization of `HasPathwiseLimitingVelocity`. -/
theorem hasPathwiseLimitingVelocity_iff (Q : Measure (Env d)) :
    HasPathwiseLimitingVelocity Q ↔
      ∀ᵐ ω ∂Q, ∀ᵐ x ∂quenchedPathLaw ω,
        ∃ v : EuclideanSpace ℝ (Fin d), HasLimitingVelocity x v := Iff.rfl

/-- `HasPathwiseLimitingVelocity Q` is equivalent to almost-sure existence of a limiting velocity
under `annealedPathLaw Q`. -/
theorem hasPathwiseLimitingVelocity_iff_annealed (Q : Measure (Env d)) :
    HasPathwiseLimitingVelocity Q ↔
      ∀ᵐ x ∂annealedPathLaw Q, ∃ v : EuclideanSpace ℝ (Fin d), HasLimitingVelocity x v :=
  (annealedPathLaw_ae_iff Q measurableSet_exists_hasLimitingVelocity).symm

/-- Quenched existence of an environment-measurable limiting velocity under `Q`: for `Q`-almost
every `ω`, there exists `v` (independent of trajectory) such that `quenchedPathLaw ω`-a.s.
`X_n / n → v`. -/
def HasQuenchedVelocity (Q : Measure (Env d)) : Prop :=
  ∀ᵐ ω ∂Q, ∃ v : EuclideanSpace ℝ (Fin d), ∀ᵐ x ∂quenchedPathLaw ω, HasLimitingVelocity x v

/-- Unfolding characterization of `HasQuenchedVelocity`. -/
theorem hasQuenchedVelocity_iff (Q : Measure (Env d)) :
    HasQuenchedVelocity Q ↔
      ∀ᵐ ω ∂Q, ∃ v : EuclideanSpace ℝ (Fin d), ∀ᵐ x ∂quenchedPathLaw ω, HasLimitingVelocity x v :=
  Iff.rfl

/-- Quenched velocity existence implies pathwise limiting velocity existence. -/
theorem HasQuenchedVelocity.hasPathwiseLimitingVelocity {Q : Measure (Env d)}
    (h : HasQuenchedVelocity Q) : HasPathwiseLimitingVelocity Q :=
  h.mono fun _ ⟨v, hv⟩ ↦ hv.mono fun _ hx ↦ ⟨v, hx⟩

/-- Canonical Borel-measurable quenched velocity vector $V(\omega) \in \mathbb{R}^d$ assigned to an
environment $\omega$, extracted coordinatewise via bounded `arctan`-shifted Lebesgue integrals
under `quenchedPathLaw ω` so that $V(\omega) = v$ whenever $P^\omega$-a.s. $n^{-1} X_n \to v$. -/
def quenchedVelocity (ω : Env d) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦
    Real.tan ((limsup (fun n : ℕ ↦
      ∫⁻ x, ENNReal.ofReal (Real.arctan ((n : ℝ)⁻¹ * (x n i : ℝ)) + Real.pi / 2)
        ∂quenchedPathLaw ω) atTop).toReal - Real.pi / 2)

/-- Definitional expansion of `quenchedVelocity`. -/
theorem quenchedVelocity_def (ω : Env d) :
    quenchedVelocity ω = (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦
      Real.tan ((limsup (fun n : ℕ ↦
        ∫⁻ x, ENNReal.ofReal (Real.arctan ((n : ℝ)⁻¹ * (x n i : ℝ)) + Real.pi / 2)
          ∂quenchedPathLaw ω) atTop).toReal - Real.pi / 2) := (rfl)

/-- The canonical quenched velocity map `ω ↦ quenchedVelocity ω` is Borel-measurable. -/
@[fun_prop]
theorem measurable_quenchedVelocity : Measurable (quenchedVelocity (d := d)) := by
  unfold quenchedVelocity
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp (measurable_pi_iff.2 ?_)
  intro i
  have htan : Measurable Real.tan := by
    have h : Real.tan = fun x ↦ Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
    exact h ▸ Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  refine htan.comp ((Measurable.ennreal_toReal (Measurable.limsup fun n ↦ ?_)).sub_const _)
  have hc : Measurable fun x : ℕ → Site d ↦ (n : ℝ)⁻¹ * (x n i : ℝ) :=
    ((Measurable.of_discrete (f := fun z : Site d ↦ (z i : ℝ))).comp
      (measurable_pi_apply n)).const_mul _
  exact (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp
    ((Real.continuous_arctan.measurable.comp hc).add_const _))).comp measurable_quenchedPathLaw

/-- Whenever `quenchedPathLaw ω`-almost every trajectory has limiting velocity `v`, the canonical
measurable selector satisfies `quenchedVelocity ω = v`. -/
theorem quenchedVelocity_eq_of_ae_hasLimitingVelocity {ω : Env d} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ᵐ x ∂quenchedPathLaw ω, HasLimitingVelocity x v) :
    quenchedVelocity ω = v := by
  ext i
  let g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (Real.arctan r + Real.pi / 2)
  have hcoord : ∀ᵐ x ∂quenchedPathLaw ω,
      Tendsto (fun n : ℕ ↦ g ((n : ℝ)⁻¹ * (x n i : ℝ))) atTop (𝓝 (g (v i))) := by
    filter_upwards [hv] with x hx
    have hproj : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (x n i : ℝ)) atTop (𝓝 (v i)) :=
      (((EuclideanSpace.proj i).continuous.tendsto v).comp hx).congr fun n ↦ by simp
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((Real.continuous_arctan.tendsto (v i)).comp hproj).add tendsto_const_nhds)
  have hmeas : ∀ n : ℕ, Measurable fun x : ℕ → Site d ↦ g ((n : ℝ)⁻¹ * (x n i : ℝ)) := fun n ↦
    ENNReal.measurable_ofReal.comp ((Real.continuous_arctan.measurable.comp
      (((Measurable.of_discrete (f := fun z : Site d ↦ (z i : ℝ))).comp
        (measurable_pi_apply n)).const_mul _)).add_const _)
  have hbound : ∀ n : ℕ, (fun x : ℕ → Site d ↦ g ((n : ℝ)⁻¹ * (x n i : ℝ))) ≤ᵐ[quenchedPathLaw ω]
      fun _ ↦ ENNReal.ofReal Real.pi := fun n ↦ ae_of_all _ fun x ↦
    ENNReal.ofReal_le_ofReal (by linarith [Real.arctan_lt_pi_div_two ((n : ℝ)⁻¹ * (x n i : ℝ))])
  have htend := tendsto_lintegral_of_dominated_convergence _ hmeas hbound (by simp) hcoord
  rw [lintegral_const, measure_univ, mul_one] at htend
  have hnn : 0 ≤ Real.arctan (v i) + Real.pi / 2 := by
    linarith [Real.neg_pi_div_two_lt_arctan (v i)]
  change Real.tan ((limsup (fun n : ℕ ↦ ∫⁻ x, g ((n : ℝ)⁻¹ * (x n i : ℝ)) ∂quenchedPathLaw ω)
    atTop).toReal - Real.pi / 2) = v i
  rw [htend.limsup_eq]
  simp only [g, ENNReal.toReal_ofReal hnn, add_sub_cancel_right, Real.tan_arctan]

/-- `HasQuenchedVelocity Q` holds if and only if `quenchedPathLaw ω`-a.s. `X_n / n →`
`quenchedVelocity ω` for `Q`-almost every environment `ω`. -/
theorem hasQuenchedVelocity_iff_ae_quenchedVelocity (Q : Measure (Env d)) :
    HasQuenchedVelocity Q ↔
      ∀ᵐ ω ∂Q, ∀ᵐ x ∂quenchedPathLaw ω, HasLimitingVelocity x (quenchedVelocity ω) := by
  refine ⟨fun h ↦ h.mono fun ω ⟨v, hv⟩ ↦ ?_, fun h ↦ h.mono fun ω hω ↦ ⟨quenchedVelocity ω, hω⟩⟩
  rwa [quenchedVelocity_eq_of_ae_hasLimitingVelocity hv]

/-- Deterministic quenched limiting velocity `v`: for `Q`-a.e. `ω`, `P^ω`-a.s. `X_n / n → v`. -/
def HasDeterministicQuenchedVelocity (Q : Measure (Env d)) (v : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ᵐ ω ∂Q, ∀ᵐ x ∂quenchedPathLaw ω, HasLimitingVelocity x v

/-- Unfolding characterization of `HasDeterministicQuenchedVelocity`. -/
theorem hasDeterministicQuenchedVelocity_iff (Q : Measure (Env d))
    (v : EuclideanSpace ℝ (Fin d)) :
    HasDeterministicQuenchedVelocity Q v ↔
      ∀ᵐ ω ∂Q, ∀ᵐ x ∂quenchedPathLaw ω, HasLimitingVelocity x v := Iff.rfl

/-- A deterministic quenched limiting velocity implies `HasQuenchedVelocity`. -/
theorem HasDeterministicQuenchedVelocity.hasQuenchedVelocity {Q : Measure (Env d)}
    {v : EuclideanSpace ℝ (Fin d)} (h : HasDeterministicQuenchedVelocity Q v) :
    HasQuenchedVelocity Q := h.mono fun _ hω ↦ ⟨v, hω⟩

/-- Deterministic annealed limiting velocity `v`: `X_n / n → v` a.s. under `annealedPathLaw Q`. -/
def HasDeterministicAnnealedVelocity (Q : Measure (Env d)) (v : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ᵐ x ∂annealedPathLaw Q, HasLimitingVelocity x v

/-- Unfolding characterization of `HasDeterministicAnnealedVelocity`. -/
theorem hasDeterministicAnnealedVelocity_iff (Q : Measure (Env d))
    (v : EuclideanSpace ℝ (Fin d)) :
    HasDeterministicAnnealedVelocity Q v ↔ ∀ᵐ x ∂annealedPathLaw Q, HasLimitingVelocity x v :=
  Iff.rfl

/-- Deterministic annealed limiting velocity is equivalent to deterministic quenched limiting
velocity for every environment law `Q`. -/
theorem hasDeterministicAnnealedVelocity_iff_quenched (Q : Measure (Env d))
    (v : EuclideanSpace ℝ (Fin d)) :
    HasDeterministicAnnealedVelocity Q v ↔ HasDeterministicQuenchedVelocity Q v :=
  annealedPathLaw_ae_iff Q (measurableSet_hasLimitingVelocity v)

end VelocityPredicates

/-! ### 5. Base Case (under standard Lean axioms): Homogeneous RWRE Strong Law of Large Numbers -/

section HomogeneousBaseCase

variable {d : ℕ}

local instance instMeasurableAdd₂Site : MeasurableAdd₂ (Site d) := ⟨Measurable.of_discrete⟩

/-- In a spatially constant environment `fun _ ↦ μ`, the quenched RWRE kernel agrees with the
homogeneous additive random walk kernel `(stepLaw μ).additiveWalk`. -/
theorem rwreKernel_const (μ : LocalEnv d) :
    rwreKernel (fun _ : Site d ↦ μ) = (stepLaw μ).additiveWalk := by
  ext x : 1
  rw [rwreKernel_apply, Measure.additiveWalk_apply, stepLaw_def,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- **Homogeneous RWRE Strong Law of Large Numbers**: in a spatially constant environment
`fun _ ↦ μ`, the quenched path law almost surely has limiting velocity `meanStep μ`. -/
theorem ae_hasLimitingVelocity_quenchedPathLaw_const (μ : LocalEnv d) :
    ∀ᵐ x ∂quenchedPathLaw (fun _ : Site d ↦ μ), HasLimitingVelocity x (meanStep μ) := by
  set P : Measure (ℕ → Site d) := Measure.infinitePi fun _ : ℕ ↦ stepLaw μ
  have hU : ∀ n : ℕ, Measurable (fun (u : ℕ → Site d) ↦ u n) := measurable_pi_apply
  have hindep : iIndepFun (fun n (u : ℕ → Site d) ↦ u n) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ stepLaw μ) (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hlaw_coord : ∀ n : ℕ, HasLaw (fun (u : ℕ → Site d) ↦ u n) (stepLaw μ) P := fun n ↦
    ⟨(hU n).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ stepLaw μ) n⟩
  have hwalk := TauCeti.Probability.hasLaw_markovChainLaw_partialSums
    hU hindep hlaw_coord (0 : Site d)
  have hq : quenchedPathLaw (fun _ : Site d ↦ μ) =
      P.map (fun (u : ℕ → Site d) (n : ℕ) ↦ (0 : Site d) + ∑ j ∈ Finset.range n, u j) := by
    have hlaw_mc : HasLaw (fun (u : ℕ → Site d) (n : ℕ) ↦ (0 : Site d) + ∑ j ∈ Finset.range n, u j)
        (quenchedPathLaw (fun _ : Site d ↦ μ)) P := by
      rw [quenchedPathLaw_def, TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
        (Measure.dirac (0 : Site d)) (rwreKernel (fun _ : Site d ↦ μ))
        (fun n ↦ (Measurable.const_add (Finset.measurable_sum (Finset.range n) fun j _ ↦
          hU j) (0 : Site d)).aemeasurable)]
      intro n w
      have h1 := ((TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
        (Measure.dirac (0 : Site d)) (stepLaw μ).additiveWalk
        (fun k ↦ (Measurable.const_add (Finset.measurable_sum (Finset.range k) fun j _ ↦
          hU j) (0 : Site d)).aemeasurable)).mp hwalk) n w
      simpa [rwreKernel_const μ] using h1
    exact hlaw_mc.map_eq.symm
  rw [hq, ae_map_iff hwalk.aemeasurable (measurableSet_hasLimitingVelocity (meanStep μ))]
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi (stepLaw μ)
    (integrable_latticeToEuclidean_stepLaw μ)
  rw [integral_latticeToEuclidean_stepLaw] at hslln
  filter_upwards [hslln] with u hu
  rw [hasLimitingVelocity_iff]
  exact hu.congr fun n ↦ by rw [zero_add, latticeToEuclidean_sum]

/-- Base case (under standard Lean axioms) for i.i.d. RWRE: when the single-site environment law is
  a point mass
`Measure.dirac μ`, the product environment law has deterministic quenched limiting velocity
`meanStep μ`. -/
theorem hasDeterministicQuenchedVelocity_infinitePi_dirac (μ : LocalEnv d) :
    HasDeterministicQuenchedVelocity (Measure.infinitePi fun _ : Site d ↦ Measure.dirac μ)
      (meanStep μ) := by
  rw [hasDeterministicQuenchedVelocity_iff, Measure.infinitePi_dirac, ae_dirac_iff]
  · exact ae_hasLimitingVelocity_quenchedPathLaw_const μ
  · exact measurableSet_ae_quenchedPathLaw (measurableSet_hasLimitingVelocity (meanStep μ))

/-- Base case (under standard Lean axioms): the degenerate i.i.d. product environment law
`Measure.infinitePi (fun _ ↦ Measure.dirac μ)` satisfies `HasQuenchedVelocity`. -/
theorem hasQuenchedVelocity_infinitePi_dirac (μ : LocalEnv d) :
    HasQuenchedVelocity (Measure.infinitePi fun _ : Site d ↦ Measure.dirac μ) :=
  (hasDeterministicQuenchedVelocity_infinitePi_dirac μ).hasQuenchedVelocity

/-- Base case (under standard Lean axioms): `Measure.infinitePi (fun _ ↦ Measure.dirac μ)` satisfies
`HasPathwiseLimitingVelocity`. -/
theorem hasPathwiseLimitingVelocity_infinitePi_dirac (μ : LocalEnv d) :
    HasPathwiseLimitingVelocity (Measure.infinitePi fun _ : Site d ↦ Measure.dirac μ) :=
  (hasQuenchedVelocity_infinitePi_dirac μ).hasPathwiseLimitingVelocity

end HomogeneousBaseCase

/-! ### 6. Deterministic Ballistic and Oscillating Environment Witnesses -/

section DeterministicAndOscillatingWitnesses

/-- Deterministic orbit started at `0` following a step field `f : Site d → Step d`. -/
def detOrbit {d : ℕ} (f : Site d → Step d) : ℕ → Site d
  | 0 => 0
  | n + 1 => detOrbit f n + stepVec d (f (detOrbit f n))

/-- The deterministic orbit starts at `0`. -/
@[simp] theorem detOrbit_zero {d : ℕ} (f : Site d → Step d) : detOrbit f 0 = 0 := (rfl)

/-- Step recurrence of `detOrbit`. -/
@[simp] theorem detOrbit_succ {d : ℕ} (f : Site d → Step d) (n : ℕ) :
    detOrbit f (n + 1) = detOrbit f n + stepVec d (f (detOrbit f n)) := (rfl)

/-- Deterministic environment placing a Dirac mass at `f x` at each site `x`. -/
def detEnv {d : ℕ} (f : Site d → Step d) : Env d := fun x ↦ diracStep (f x)

/-- Definitional expansion of `detEnv`. -/
theorem detEnv_def {d : ℕ} (f : Site d → Step d) : detEnv f = fun x ↦ diracStep (f x) := (rfl)

/-- Sitewise evaluation of `detEnv`. -/
@[simp] theorem detEnv_apply {d : ℕ} (f : Site d → Step d) (x : Site d) :
    detEnv f x = diracStep (f x) := (rfl)

/-- The quenched path law in `detEnv f` is `Measure.dirac (detOrbit f)`. -/
theorem quenchedPathLaw_detEnv {d : ℕ} (f : Site d → Step d) :
    quenchedPathLaw (detEnv f) = Measure.dirac (detOrbit f) := by
  have hlaw : HasLaw (fun x n ↦ x n) (quenchedPathLaw (detEnv f)) (Measure.dirac (detOrbit f)) := by
    rw [quenchedPathLaw_def, TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
      (Measure.dirac (0 : Site d)) (rwreKernel (detEnv f))
      (fun n ↦ (measurable_pi_apply n).aemeasurable)]
    intro n w
    have hproj : Measurable fun (x : ℕ → Site d) (i : Fin (n + 1)) ↦ x i.1 :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      Measure.map_dirac' hproj (detOrbit f), Measure.dirac_apply' _ (measurableSet_singleton w)]
    by_cases hw : (fun i : Fin (n + 1) ↦ detOrbit f i.1) = w
    · subst hw
      simp only [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, Fin.val_zero,
        detOrbit_zero, Measure.dirac_apply' _ (measurableSet_singleton _), one_mul]
      exact (Finset.prod_eq_one fun i _ ↦ by
        simp [detOrbit_succ, Measure.dirac_apply' _ (measurableSet_singleton _)]).symm
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hw)]; symm
      by_cases h0 : w 0 = 0
      · have hex : ∃ i : Fin n, w i.succ ≠ w i.castSucc + stepVec d (f (w i.castSucc)) := by
          by_contra hall; push Not at hall; apply hw; funext ⟨k, hk⟩
          induction k with
          | zero => exact h0.symm
          | succ k ih =>
            have hk' : k < n := Nat.lt_of_succ_lt_succ hk
            simpa [detOrbit_succ, ih (Nat.lt_trans hk' (Nat.lt_succ_self n))] using
              (hall ⟨k, hk'⟩).symm
        obtain ⟨i, hi⟩ := hex
        have hker : rwreKernel (detEnv f) (w i.castSucc) {w i.succ} = 0 := by
          rw [rwreKernel_apply, detEnv_apply, toMeasure_diracStep,
            Measure.map_dirac' Measurable.of_discrete _,
            Measure.dirac_apply' _ (measurableSet_singleton _),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hi.symm)]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hker, mul_zero]
      · simp [Measure.dirac_apply' _ (measurableSet_singleton _), Ne.symm h0]
  simpa using hlaw.map_eq.symm

private theorem holds_of_ae_dirac {α : Type*} [MeasurableSpace α] {a : α} {P : α → Prop}
    (h : ∀ᵐ x ∂Measure.dirac a, P x) : P a := by
  rw [ae_iff] at h; by_contra hna
  exact zero_ne_one (h ▸ Measure.dirac_apply_of_mem hna)

/-- Nontrivial positive witness: the constant-drift environment `fun _ ↦ diracStep (0, true)`
satisfies `HasDeterministicQuenchedVelocity` with velocity $e_0$. -/
theorem hasDeterministicQuenchedVelocity_dirac_const (d : ℕ) [NeZero d] :
    HasDeterministicQuenchedVelocity
      (Measure.dirac (fun _ : Site d ↦ diracStep ((0 : Fin d), true)))
      (latticeToEuclidean d (stepVec d (0, true))) := by
  have h := hasDeterministicQuenchedVelocity_infinitePi_dirac (diracStep ((0 : Fin d), true))
  rwa [Measure.infinitePi_dirac, meanStep_diracStep] at h

/-- Nontrivial positive witness: `Measure.dirac (fun _ ↦ diracStep (0, true))` satisfies
`HasQuenchedVelocity`. -/
theorem hasQuenchedVelocity_dirac_const (d : ℕ) [NeZero d] :
    HasQuenchedVelocity (Measure.dirac (fun _ : Site d ↦ diracStep ((0 : Fin d), true))) :=
  (hasDeterministicQuenchedVelocity_dirac_const d).hasQuenchedVelocity

private def oscStep (n : ℕ) : Step 2 :=
  if Even (Nat.log 2 (n + 1)) then (0, true) else (1, true)

private def oscField (x : Site 2) : Step 2 := oscStep (x 0 + x 1).toNat

/-- Self-avoiding oscillating deterministic environment on $\mathbb{Z}^2$ whose orbit has no
limiting velocity. -/
def oscEnv : Env 2 := detEnv oscField

private theorem detOrbit_oscField_coord_sum (n : ℕ) :
    detOrbit oscField n 0 + detOrbit oscField n 1 = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [detOrbit_succ, Pi.add_apply, oscField]; unfold oscStep; split_ifs <;> simp <;> omega

private theorem detOrbit_oscField_block (k : ℕ) :
    detOrbit oscField (2 ^ (k + 1) - 1) 0 =
      detOrbit oscField (2 ^ k - 1) 0 + if Even k then (2 ^ k : ℤ) else 0 := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have hstep : ∀ t : ℕ, t ≤ 2 ^ k →
      detOrbit oscField (2 ^ k - 1 + t) 0 =
        detOrbit oscField (2 ^ k - 1) 0 + if Even k then (t : ℤ) else 0 := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hlog : Nat.log 2 (2 ^ k - 1 + t + 1) = k := by
        rw [Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)]; omega
      rw [show 2 ^ k - 1 + (t + 1) = (2 ^ k - 1 + t) + 1 by omega, detOrbit_succ, Pi.add_apply,
        oscField, detOrbit_oscField_coord_sum, Int.toNat_natCast, oscStep, hlog, ih (by omega)]
      split_ifs <;> simp [add_assoc]
  rw [show 2 ^ (k + 1) - 1 = 2 ^ k - 1 + 2 ^ k by omega]
  simpa using hstep (2 ^ k) le_rfl

private theorem three_mul_detOrbit_oscField_pow (m : ℕ) :
    3 * detOrbit oscField (2 ^ (2 * m + 1) - 1) 0 = (2 ^ (2 * m + 2) : ℤ) - 1 ∧
      3 * detOrbit oscField (2 ^ (2 * m + 2) - 1) 0 = (2 ^ (2 * m + 2) : ℤ) - 1 := by
  induction m with
  | zero =>
    have h1 : detOrbit oscField 1 0 = 1 := by
      change detOrbit oscField 0 0 + stepVec 2 (oscField (detOrbit oscField 0)) 0 = 1
      simp [oscField, oscStep]
    have h2 : detOrbit oscField 3 0 = detOrbit oscField 1 0 := by
      simpa [show ¬ Even (1 : ℕ) by decide] using detOrbit_oscField_block 1
    exact ⟨by simp [h1], by simp [h2, h1]⟩
  | succ m ih =>
    have hev : Even (2 * m + 2) := ⟨m + 1, by omega⟩
    have hodd : ¬ Even (2 * (m + 1) + 1) := by rintro ⟨r, hr⟩; omega
    have hb1 : detOrbit oscField (2 ^ (2 * (m + 1) + 1) - 1) 0 =
        detOrbit oscField (2 ^ (2 * m + 2) - 1) 0 + (2 ^ (2 * m + 2) : ℤ) := by
      have h := detOrbit_oscField_block (2 * m + 2)
      rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega] at h; simpa [hev] using h
    have hb2 : detOrbit oscField (2 ^ (2 * (m + 1) + 2) - 1) 0 =
        detOrbit oscField (2 ^ (2 * (m + 1) + 1) - 1) 0 := by
      have h := detOrbit_oscField_block (2 * (m + 1) + 1)
      rw [show 2 * (m + 1) + 1 + 1 = 2 * (m + 1) + 2 by omega] at h; simpa [hodd] using h
    have hpow : (2 : ℤ) ^ (2 * (m + 1) + 2) = 4 * (2 : ℤ) ^ (2 * m + 2) := by
      rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega, pow_add]; ring
    exact ⟨by rw [hb1, mul_add, ih.2, hpow]; ring, by rw [hb2, hb1, mul_add, ih.2, hpow]; ring⟩

/-- Hypothesis-sharpness witness: the non-stationary deterministic oscillating environment `oscEnv`
on $\mathbb{Z}^2$ fails `HasPathwiseLimitingVelocity`, showing that spatial stationarity / i.i.d.
structure cannot be omitted in pathwise limiting velocity existence theorems. -/
theorem not_hasPathwiseLimitingVelocity_oscEnv :
    ¬ HasPathwiseLimitingVelocity (Measure.dirac oscEnv) := by
  intro h
  have hae := holds_of_ae_dirac h
  rw [oscEnv, quenchedPathLaw_detEnv] at hae
  obtain ⟨v, hv'⟩ :=
    holds_of_ae_dirac (P := fun x ↦ ∃ v : EuclideanSpace ℝ (Fin 2), HasLimitingVelocity x v) hae
  have hcoord : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (detOrbit oscField n 0 : ℝ)) atTop (𝓝 (v 0)) :=
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto v).comp hv').congr fun _ ↦ by simp
  have hsub : ∀ r : ℕ, Tendsto (fun m : ℕ ↦ 2 ^ (2 * m + r) - 1) atTop atTop := fun r ↦
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by
      have hlt : 2 * m + r < 2 ^ (2 * m + r) := Nat.lt_two_pow_self; omega⟩
  have hpow_cast : ∀ k : ℕ, 1 ≤ k →
      ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 ∧ (0 : ℝ) < (2 : ℝ) ^ k - 1 := fun k hk ↦ by
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hgt := lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
    have hc : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact ⟨hc, by rw [← hc]; exact Nat.cast_pos.mpr (by omega)⟩
  have hv_third : v 0 = (1 / 3 : ℝ) := by
    have ht1 : Tendsto (fun _ : ℕ ↦ (1 / 3 : ℝ)) atTop (𝓝 (v 0)) :=
      (hcoord.comp (hsub 2)).congr fun m ↦ by
        dsimp only [Function.comp]
        obtain ⟨hcast, hpos⟩ := hpow_cast (2 * m + 2) (by omega)
        have h3R : (3 : ℝ) * (detOrbit oscField (2 ^ (2 * m + 2) - 1) 0 : ℝ) =
            (2 : ℝ) ^ (2 * m + 2) - 1 := by exact_mod_cast (three_mul_detOrbit_oscField_pow m).2
        rw [hcast]; field_simp [hpos.ne']; linarith
    exact tendsto_nhds_unique ht1 tendsto_const_nhds
  have hv_ge : (2 / 3 : ℝ) ≤ v 0 := by
    refine ge_of_tendsto (hcoord.comp (hsub 1)) (Eventually.of_forall fun m ↦ ?_)
    dsimp only [Function.comp]
    obtain ⟨hcast, hpos⟩ := hpow_cast (2 * m + 1) (by omega)
    have h3R : (3 : ℝ) * (detOrbit oscField (2 ^ (2 * m + 1) - 1) 0 : ℝ) =
        (2 : ℝ) ^ (2 * m + 2) - 1 := by exact_mod_cast (three_mul_detOrbit_oscField_pow m).1
    have hpow : (2 : ℝ) ^ (2 * m + 2) = 2 * (2 : ℝ) ^ (2 * m + 1) := by rw [pow_succ']
    rw [hcast, le_inv_mul_iff₀ hpos]; linarith
  linarith

/-- Hypothesis-sharpness witness: `oscEnv` on $\mathbb{Z}^2$ also fails `HasQuenchedVelocity`. -/
theorem not_hasQuenchedVelocity_oscEnv : ¬ HasQuenchedVelocity (Measure.dirac oscEnv) :=
  fun h ↦ not_hasPathwiseLimitingVelocity_oscEnv h.hasPathwiseLimitingVelocity

end DeterministicAndOscillatingWitnesses

end ProbabilityTheory.RWRE

end

end
