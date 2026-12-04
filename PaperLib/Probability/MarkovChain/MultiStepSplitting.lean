/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.NummelinSplitting

import Mathlib.Probability.Kernel.RadonNikodym
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Multi-Step Nummelin Splitting on `m`-Step Blocks (`m ≥ 1`)

Reusable multi-step (`m ≥ 1`) Nummelin split Markov chain construction on a countably generated
measurable state space `(S, 𝒮)` when the `m`-step kernel `κ ^ m` satisfies small-set Doeblin
minorization `IsSmallSetDoeblinMinorized (κ ^ m) C δ ν` (`0 < m`, `0 < δ ≤ 1`,
`MeasurableSet C`) (Nummelin 1978, 1984; Meyn–Tweedie 2009; Adamczak 2008).

1. **`m`-step block combinators and path-block kernels**: `blockLast`, `constBlock`, `blockProj`,
   `flattenBlock`, initial `m`-step path-block kernel `initBlockKernel`, transition `m`-step
   path-block kernel `pathBlockKernel`, block step kernel `blockStepKernel`, coin-flip lifting
   kernel `blockCoinKernel`, lifted initial block law `blockLiftMeasure`, and lifted minorization
   reference measure `refBlockNuMeasure`.
2. **Radon–Nikodym multi-step split kernel**: via the Radon–Nikodym density
   `min (Kernel.rnDeriv (const (δ • ν)) ((pathBlockKernel κ m).map (blockLast hm)) x ...) 1`
   on countably generated `(S, 𝒮)`, constructs `multiSplitSubKernel`, `multiSplitTrueKernel`,
   `multiSplitFalseKernel`, `multiSplitStepKernel`, and
   `multiSplitKernel = blockCoinKernel ∘ₖ multiSplitStepKernel`.
3. **Exact trajectory projection and `m = 1` skeleton projection**:
   - `multiSplitKernel_map_blockProj`: projecting `multiSplitKernel` onto `(blockLast B, b)` yields
     the `m = 1` Nummelin split kernel of `κ ^ m`.
   - `markovChainLaw_multiSplitKernel_map_blockProj`: the `blockProj` image of the multi-step
     split chain equals the `m = 1` split chain of `κ ^ m`.
   - `markovChainLaw_multiSplitKernel_map_fst`: dropping the coin flags yields the `Fin m → S`
     block chain driven by `blockStepKernel κ hm`.
   - `markovChainLaw_multiSplitKernel_map_flattenBlock`: flattening the `(Fin m → S)` blocks
     along `flattenBlock hm` recovers `markovChainLaw ξ κ` exactly.

## Main declarations

* `ProbabilityTheory.blockLast`, `ProbabilityTheory.constBlock`, `ProbabilityTheory.blockProj`,
  `ProbabilityTheory.flattenBlock`.
* `ProbabilityTheory.initBlockKernel`, `ProbabilityTheory.pathBlockKernel`,
  `ProbabilityTheory.blockStepKernel`, `ProbabilityTheory.blockCoinKernel`,
  `ProbabilityTheory.blockLiftMeasure`, `ProbabilityTheory.refBlockNuMeasure`.
* `ProbabilityTheory.multiSplitSubKernel`, `ProbabilityTheory.multiSplitTrueKernel`,
  `ProbabilityTheory.multiSplitFalseKernel`, `ProbabilityTheory.multiSplitStepKernel`,
  `ProbabilityTheory.multiSplitKernel`.
* `ProbabilityTheory.multiSplit_mixture_eq`, `ProbabilityTheory.isMarkovKernel_multiSplitKernel`,
  `ProbabilityTheory.multiSplitKernel_map_blockProj`,
  `ProbabilityTheory.markovChainLaw_multiSplitKernel_map_blockProj`,
  `ProbabilityTheory.markovChainLaw_multiSplitKernel_map_fst`,
  `ProbabilityTheory.markovChainLaw_multiSplitKernel_map_flattenBlock`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. `m`-Step Block Combinators and Lifted Path-Block Kernels -/

section BlockCombinators
variable {S : Type*}

/-- Last coordinate `B (m - 1)` of an `m`-step block `B : Fin m → S` (`0 < m`). -/
@[expose] def blockLast {m : ℕ} (hm : 0 < m) (B : Fin m → S) : S :=
  B ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩

theorem blockLast_def {m : ℕ} (hm : 0 < m) (B : Fin m → S) :
    blockLast hm B = B ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := rfl

/-- Constant `m`-step block `(x, …, x) : Fin m → S`. -/
@[expose] def constBlock (m : ℕ) (x : S) : Fin m → S := fun _ ↦ x

theorem constBlock_def (m : ℕ) (x : S) : constBlock m x = fun _ ↦ x := rfl

@[simp, grind =] theorem blockLast_constBlock {m : ℕ} (hm : 0 < m) (x : S) :
    blockLast hm (constBlock m x) = x := rfl

/-- Projection `(B, b) ↦ (blockLast hm B, b)` from augmented blocks to `S × Bool`. -/
@[expose] def blockProj {m : ℕ} (hm : 0 < m) (p : (Fin m → S) × Bool) : S × Bool :=
  (blockLast hm p.1, p.2)

theorem blockProj_def {m : ℕ} (hm : 0 < m) (p : (Fin m → S) × Bool) :
    blockProj hm p = (blockLast hm p.1, p.2) := rfl

@[simp, grind =] theorem blockProj_fst {m : ℕ} (hm : 0 < m) (p : (Fin m → S) × Bool) :
    (blockProj hm p).1 = blockLast hm p.1 := rfl

@[simp, grind =] theorem blockProj_snd {m : ℕ} (hm : 0 < m) (p : (Fin m → S) × Bool) :
    (blockProj hm p).2 = p.2 := rfl

/-- Flatten a trajectory `V : ℕ → (Fin m → S) × Bool` of `m`-blocks into `ℕ → S`. -/
@[expose] def flattenBlock {m : ℕ} (hm : 0 < m) (V : ℕ → (Fin m → S) × Bool) (i : ℕ) : S :=
  (V (i / m)).1 ⟨i % m, Nat.mod_lt i hm⟩

theorem flattenBlock_def {m : ℕ} (hm : 0 < m) (V : ℕ → (Fin m → S) × Bool) (i : ℕ) :
    flattenBlock hm V i = (V (i / m)).1 ⟨i % m, Nat.mod_lt i hm⟩ := rfl

@[simp, grind =] theorem flattenBlock_mul_add {m : ℕ} (hm : 0 < m) (V : ℕ → (Fin m → S) × Bool)
    (q : ℕ) (j : Fin m) : flattenBlock hm V (q * m + j.1) = (V q).1 j := by
  have hdiv : (q * m + j.1) / m = q := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt j.isLt, zero_add]
  have hmod : (q * m + j.1) % m = j.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  simp only [flattenBlock_def, hdiv, hmod, Fin.eta]

section Measurable
variable [MeasurableSpace S]

@[fun_prop] theorem measurable_blockLast {m : ℕ} (hm : 0 < m) :
    Measurable (blockLast (S := S) hm) := measurable_pi_apply _

@[fun_prop] theorem measurable_constBlock (m : ℕ) : Measurable (constBlock (S := S) m) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_id

@[fun_prop] theorem measurable_blockProj {m : ℕ} (hm : 0 < m) :
    Measurable (blockProj (S := S) hm) :=
  (measurable_blockLast hm).comp measurable_fst |>.prodMk measurable_snd

@[fun_prop] theorem measurable_flattenBlock {m : ℕ} (hm : 0 < m) :
    Measurable (flattenBlock (S := S) hm) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply _).comp (measurable_fst.comp (measurable_pi_apply (i / m)))

end Measurable
end BlockCombinators

section LiftedBlockKernels
variable {S : Type*} [MeasurableSpace S]

/-- **Initial `m`-step block kernel**: maps starting state `x` to the length-`m` prefix law
`(X₀, …, X_{m-1})` started at `x`. -/
@[expose] def initBlockKernel (κ : Kernel S S) [IsMarkovKernel κ] (m : ℕ) :
    Kernel S (Fin m → S) :=
  κ.markovChainKernel.map (fun ω (i : Fin m) ↦ ω i.1)

theorem initBlockKernel_def (κ : Kernel S S) [IsMarkovKernel κ] (m : ℕ) :
    initBlockKernel κ m = κ.markovChainKernel.map (fun ω (i : Fin m) ↦ ω i.1) := rfl

/-- `initBlockKernel κ m` is a Markov kernel. -/
instance isMarkovKernel_initBlockKernel (κ : Kernel S S) [IsMarkovKernel κ] (m : ℕ) :
    IsMarkovKernel (initBlockKernel κ m) :=
  Kernel.IsMarkovKernel.map _ (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

@[simp, grind =] theorem initBlockKernel_map_blockLast (κ : Kernel S S) [IsMarkovKernel κ]
    {m : ℕ} (hm : 0 < m) : (initBlockKernel κ m).map (blockLast hm) = κ ^ (m - 1) := by
  have hm1 : Measurable fun (ω : ℕ → S) (i : Fin m) ↦ ω i.1 :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [initBlockKernel_def, ← Kernel.map_comp_right _ hm1 (measurable_blockLast hm)]
  exact κ.markovChainKernel_map_eval (m - 1)

/-- **Next `m`-step path-block kernel**: maps state `x` to the conditional law of
`(X₁, …, X_m)` started from `x`. -/
@[expose] def pathBlockKernel (κ : Kernel S S) [IsMarkovKernel κ] (m : ℕ) :
    Kernel S (Fin m → S) :=
  κ.markovChainKernel.map (fun ω (i : Fin m) ↦ ω (i.1 + 1))

theorem pathBlockKernel_def (κ : Kernel S S) [IsMarkovKernel κ] (m : ℕ) :
    pathBlockKernel κ m = κ.markovChainKernel.map (fun ω (i : Fin m) ↦ ω (i.1 + 1)) := rfl

/-- `pathBlockKernel κ m` is a Markov kernel. -/
instance isMarkovKernel_pathBlockKernel (κ : Kernel S S) [IsMarkovKernel κ] (m : ℕ) :
    IsMarkovKernel (pathBlockKernel κ m) :=
  Kernel.IsMarkovKernel.map _ (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i.1 + 1))

/-- Coordinate-`j` marginal of `pathBlockKernel κ m` equals `κ ^ (j.1 + 1)`. -/
theorem pathBlockKernel_map_eval (κ : Kernel S S) [IsMarkovKernel κ] (m : ℕ) (j : Fin m) :
    (pathBlockKernel κ m).map (fun B : Fin m → S ↦ B j) = κ ^ (j.1 + 1) := by
  have hm1 : Measurable fun (ω : ℕ → S) (i : Fin m) ↦ ω (i.1 + 1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i.1 + 1)
  rw [pathBlockKernel_def, ← Kernel.map_comp_right _ hm1 (measurable_pi_apply j)]
  exact κ.markovChainKernel_map_eval (j.1 + 1)

@[simp, grind =] theorem pathBlockKernel_map_blockLast (κ : Kernel S S) [IsMarkovKernel κ]
    {m : ℕ} (hm : 0 < m) : (pathBlockKernel κ m).map (blockLast hm) = κ ^ m := by
  have hm1 : Measurable fun (ω : ℕ → S) (i : Fin m) ↦ ω (i.1 + 1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i.1 + 1)
  rw [pathBlockKernel_def, ← Kernel.map_comp_right _ hm1 (measurable_blockLast hm),
    show (blockLast hm ∘ fun (ω : ℕ → S) (i : Fin m) ↦ ω (i.1 + 1)) = fun ω ↦ ω m from
      funext fun ω ↦ congrArg ω (Nat.sub_add_cancel hm)]
  exact κ.markovChainKernel_map_eval m

/-- **Block-to-block Markov transition kernel** on `Fin m → S`, transitioning from `blockLast B`
via `pathBlockKernel κ m`. -/
@[expose] def blockStepKernel (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m) :
    Kernel (Fin m → S) (Fin m → S) :=
  (pathBlockKernel κ m).comap (blockLast hm) (measurable_blockLast hm)

theorem blockStepKernel_def (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m) :
    blockStepKernel κ hm = (pathBlockKernel κ m).comap (blockLast hm) (measurable_blockLast hm) :=
  rfl

/-- `blockStepKernel κ hm` is a Markov kernel. -/
instance isMarkovKernel_blockStepKernel (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m) :
    IsMarkovKernel (blockStepKernel κ hm) :=
  Kernel.IsMarkovKernel.comap _ _

/-- **Block coin-flip lifting kernel** `(Fin m → S) → (Fin m → S) × Bool`, flipping `true` with
probability `δ` iff `blockLast hm B ∈ C`. -/
@[expose] def blockCoinKernel {C : Set S} (hC : MeasurableSet C) {m : ℕ} (hm : 0 < m) (δ : ℝ) :
    Kernel (Fin m → S) ((Fin m → S) × Bool) where
  toFun B := by
    classical
    exact if blockLast hm B ∈ C then
      ENNReal.ofReal (1 - δ) • Measure.dirac (B, false) + ENNReal.ofReal δ • Measure.dirac (B, true)
    else Measure.dirac (B, false)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have hd (b : Bool) : Measurable fun B : Fin m → S ↦ Measure.dirac (B, b) A :=
      (Measure.measurable_coe hA).comp
        (Measure.measurable_dirac.comp (measurable_id.prodMk measurable_const))
    have heq : (fun B : Fin m → S ↦ (if blockLast hm B ∈ C then
          ENNReal.ofReal (1 - δ) • Measure.dirac (B, false) +
            ENNReal.ofReal δ • Measure.dirac (B, true)
        else Measure.dirac (B, false)) A) =
        fun B : Fin m → S ↦ if blockLast hm B ∈ C then
          ENNReal.ofReal (1 - δ) * Measure.dirac (B, false) A +
            ENNReal.ofReal δ * Measure.dirac (B, true) A
        else Measure.dirac (B, false) A := by
      funext B; split_ifs <;> simp
    rw [heq]
    exact Measurable.ite (hC.preimage (measurable_blockLast hm))
      ((measurable_const.mul (hd false)).add (measurable_const.mul (hd true))) (hd false)

theorem blockCoinKernel_def {C : Set S} (hC : MeasurableSet C) {m : ℕ} (hm : 0 < m) (δ : ℝ)
    (B : Fin m → S) [Decidable (blockLast hm B ∈ C)] :
    blockCoinKernel hC hm δ B = if blockLast hm B ∈ C then
      ENNReal.ofReal (1 - δ) • Measure.dirac (B, false) +
        ENNReal.ofReal δ • Measure.dirac (B, true)
    else Measure.dirac (B, false) := by
  by_cases hx : blockLast hm B ∈ C <;> simp [blockCoinKernel, hx]

@[simp, grind =] theorem blockCoinKernel_apply_of_mem {C : Set S} (hC : MeasurableSet C)
    {m : ℕ} (hm : 0 < m) (δ : ℝ) {B : Fin m → S} (hx : blockLast hm B ∈ C) :
    blockCoinKernel hC hm δ B =
      ENNReal.ofReal (1 - δ) • Measure.dirac (B, false) +
        ENNReal.ofReal δ • Measure.dirac (B, true) := by
  classical rw [blockCoinKernel_def, ite_eq_left hx]

@[simp, grind =] theorem blockCoinKernel_apply_of_notMem {C : Set S} (hC : MeasurableSet C)
    {m : ℕ} (hm : 0 < m) (δ : ℝ) {B : Fin m → S} (hx : blockLast hm B ∉ C) :
    blockCoinKernel hC hm δ B = Measure.dirac (B, false) := by
  classical rw [blockCoinKernel_def, ite_eq_right hx]

/-- For `δ ∈ [0, 1]`, `blockCoinKernel hC hm δ` is a Markov kernel. -/
theorem isMarkovKernel_blockCoinKernel {C : Set S} (hC : MeasurableSet C) {m : ℕ} (hm : 0 < m)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : IsMarkovKernel (blockCoinKernel hC hm δ) := ⟨fun B ↦ ⟨by
  by_cases hx : blockLast hm B ∈ C
  · rw [blockCoinKernel_apply_of_mem hC hm δ hx]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hδ1) hδ0, sub_add_cancel, ENNReal.ofReal_one]
  · rw [blockCoinKernel_apply_of_notMem hC hm δ hx, measure_univ]⟩⟩

@[simp, grind =] theorem blockCoinKernel_map_fst {C : Set S} (hC : MeasurableSet C)
    {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (B : Fin m → S) :
    (blockCoinKernel hC hm δ B).map Prod.fst = Measure.dirac B := by
  refine Measure.ext fun A hA ↦ ?_; rw [Measure.map_apply measurable_fst hA]
  by_cases hx : blockLast hm B ∈ C <;> by_cases hA' : B ∈ A <;>
    simp [hx, hA', Measure.dirac_apply' _ (hA.preimage measurable_fst), Measure.dirac_apply' _ hA,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hδ1) hδ0]

@[simp, grind =] theorem blockCoinKernel_map_blockProj {C : Set S} (hC : MeasurableSet C)
    {m : ℕ} (hm : 0 < m) (δ : ℝ) (B : Fin m → S) :
    (blockCoinKernel hC hm δ B).map (blockProj hm) =
      nummelinCoinKernel hC δ (blockLast hm B) := by
  have hmp : Measurable (blockProj (S := S) hm) := measurable_blockProj hm
  by_cases hx : blockLast hm B ∈ C
  · rw [blockCoinKernel_apply_of_mem hC hm δ hx, nummelinCoinKernel_apply_of_mem hC δ hx,
      Measure.map_add _ _ hmp, Measure.map_smul _ hmp.aemeasurable,
      Measure.map_smul _ hmp.aemeasurable, Measure.map_dirac' hmp, Measure.map_dirac' hmp]
    rfl
  · rw [blockCoinKernel_apply_of_notMem hC hm δ hx, nummelinCoinKernel_apply_of_notMem hC δ hx,
      Measure.map_dirac' hmp]
    rfl

private theorem blockCoinKernel_comp_map_blockProj {C : Set S} (hC : MeasurableSet C)
    {m : ℕ} (hm : 0 < m) (δ : ℝ) (μ : Measure (Fin m → S)) :
    (blockCoinKernel hC hm δ ∘ₘ μ).map (blockProj hm) =
      nummelinLiftMeasure (μ.map (blockLast hm)) hC δ := by
  rw [Measure.map_comp _ _ (measurable_blockProj hm), nummelinLiftMeasure_def]
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.bind_apply hA (Kernel.aemeasurable _),
    Measure.bind_apply hA (nummelinCoinKernel hC δ).aemeasurable,
    lintegral_map ((nummelinCoinKernel hC δ).measurable_coe hA) (measurable_blockLast hm)]
  refine lintegral_congr fun B ↦ ?_
  rw [Kernel.map_apply' _ (measurable_blockProj hm) _ hA,
    ← Measure.map_apply (measurable_blockProj hm) hA, blockCoinKernel_map_blockProj]

/-- **Lifted initial block distribution** on `(Fin m → S) × Bool` from initial state law `ξ`:
samples `(X₀, …, X_{m-1})` via `initBlockKernel κ m ∘ₘ ξ` and flips coin `Y₀` on `X_{m-1} ∈ C`. -/
@[expose] def blockLiftMeasure (κ : Kernel S S) [IsMarkovKernel κ] {C : Set S}
    (hC : MeasurableSet C) {m : ℕ} (hm : 0 < m) (δ : ℝ) (ξ : Measure S) :
    Measure ((Fin m → S) × Bool) :=
  blockCoinKernel hC hm δ ∘ₘ (initBlockKernel κ m ∘ₘ ξ)

theorem blockLiftMeasure_def (κ : Kernel S S) [IsMarkovKernel κ] {C : Set S}
    (hC : MeasurableSet C) {m : ℕ} (hm : 0 < m) (δ : ℝ) (ξ : Measure S) :
    blockLiftMeasure κ hC hm δ ξ = blockCoinKernel hC hm δ ∘ₘ (initBlockKernel κ m ∘ₘ ξ) := rfl

/-- Lifting a probability measure `ξ` along `initBlockKernel` and `blockCoinKernel`
with `δ ∈ [0, 1]` yields a probability measure. -/
theorem isProbabilityMeasure_blockLiftMeasure (κ : Kernel S S) [IsMarkovKernel κ] {C : Set S}
    (hC : MeasurableSet C) {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ξ : Measure S) [IsProbabilityMeasure ξ] :
    IsProbabilityMeasure (blockLiftMeasure κ hC hm δ ξ) := by
  have := isMarkovKernel_blockCoinKernel hC hm hδ0 hδ1
  rw [blockLiftMeasure_def]; infer_instance

@[simp, grind =] theorem blockLiftMeasure_map_fst (κ : Kernel S S) [IsMarkovKernel κ]
    {C : Set S} (hC : MeasurableSet C) {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ξ : Measure S) : (blockLiftMeasure κ hC hm δ ξ).map Prod.fst = initBlockKernel κ m ∘ₘ ξ := by
  rw [blockLiftMeasure_def, Measure.map_comp _ _ measurable_fst]
  refine Measure.ext fun A hA ↦ ?_; rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp_rw [Kernel.map_apply _ measurable_fst, blockCoinKernel_map_fst hC hm hδ0 hδ1]
  rw [← Measure.bind_apply hA Measure.measurable_dirac.aemeasurable, Measure.bind_dirac]

@[simp, grind =] theorem blockLiftMeasure_map_blockProj (κ : Kernel S S) [IsMarkovKernel κ]
    {C : Set S} (hC : MeasurableSet C) {m : ℕ} (hm : 0 < m) (δ : ℝ) (ξ : Measure S) :
    (blockLiftMeasure κ hC hm δ ξ).map (blockProj hm) =
      nummelinLiftMeasure ((κ ^ (m - 1)) ∘ₘ ξ) hC δ := by
  rw [blockLiftMeasure_def, blockCoinKernel_comp_map_blockProj,
    Measure.map_comp _ _ (measurable_blockLast hm), initBlockKernel_map_blockLast]

/-- **Reference lifted minorization measure** on `(Fin m → S) × Bool`: lifts `ν.map (constBlock m)`
along `blockCoinKernel`, so its `blockProj hm` image equals `nummelinLiftMeasure ν hC δ`. -/
@[expose] def refBlockNuMeasure {C : Set S} (hC : MeasurableSet C) {m : ℕ} (hm : 0 < m)
    (δ : ℝ) (ν : Measure S) : Measure ((Fin m → S) × Bool) :=
  blockCoinKernel hC hm δ ∘ₘ (ν.map (constBlock m))

theorem refBlockNuMeasure_def {C : Set S} (hC : MeasurableSet C) {m : ℕ} (hm : 0 < m)
    (δ : ℝ) (ν : Measure S) :
    refBlockNuMeasure hC hm δ ν = blockCoinKernel hC hm δ ∘ₘ (ν.map (constBlock m)) := rfl

/-- Lifting a probability measure `ν` along `constBlock m` and `blockCoinKernel` with `δ ∈ [0, 1]`
yields a probability measure. -/
theorem isProbabilityMeasure_refBlockNuMeasure {C : Set S} (hC : MeasurableSet C) {m : ℕ}
    (hm : 0 < m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ν : Measure S) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (refBlockNuMeasure hC hm δ ν) := by
  have := isMarkovKernel_blockCoinKernel hC hm hδ0 hδ1
  rw [refBlockNuMeasure_def]; infer_instance

@[simp, grind =] theorem refBlockNuMeasure_map_blockProj {C : Set S} (hC : MeasurableSet C)
    {m : ℕ} (hm : 0 < m) (δ : ℝ) (ν : Measure S) :
    (refBlockNuMeasure hC hm δ ν).map (blockProj hm) = nummelinLiftMeasure ν hC δ := by
  rw [refBlockNuMeasure_def, blockCoinKernel_comp_map_blockProj,
    Measure.map_map (measurable_blockLast hm) (measurable_constBlock m),
    show blockLast hm ∘ constBlock m = id from rfl, Measure.map_id]

end LiftedBlockKernels

/-! ### 2. Radon–Nikodym Multi-Step Split Kernel -/

section MultiStepSplitDefs
variable {S : Type*} [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]

private def iteKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {A : Set α}
    (hA : MeasurableSet A) (K₁ K₂ : Kernel α β) : Kernel α β where
  toFun a := by classical exact if a ∈ A then K₁ a else K₂ a
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have heq : (fun a : α ↦ (if a ∈ A then K₁ a else K₂ a) B) =
        fun a : α ↦ if a ∈ A then K₁ a B else K₂ a B := by
      funext a; split_ifs <;> rfl
    rw [heq]; exact Measurable.ite hA (K₁.measurable_coe hB) (K₂.measurable_coe hB)

private lemma iteKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {A : Set α}
    (hA : MeasurableSet A) (K₁ K₂ : Kernel α β) (a : α) [Decidable (a ∈ A)] :
    iteKernel hA K₁ K₂ a = if a ∈ A then K₁ a else K₂ a := by
  classical by_cases ha : a ∈ A <;> simp [iteKernel, ha]

private def smulKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (K : Kernel α β) : Kernel α β where
  toFun a := c • K a
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have heq : (fun a : α ↦ (c • K a) A) = fun a ↦ c * K a A := by
      funext a; rw [_root_.smul_apply, smul_eq_mul]
    rw [heq]; exact measurable_const.mul (K.measurable_coe hA)

private def multiSplitDensity (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m)
    (δ : ℝ) (ν : Measure S) (x : S) (B : Fin m → S) : ℝ≥0∞ :=
  min (Kernel.rnDeriv (Kernel.const S (ENNReal.ofReal δ • ν))
    ((pathBlockKernel κ m).map (blockLast hm)) x (blockLast hm B)) 1

private lemma measurable_multiSplitDensity (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ}
    (hm : 0 < m) (δ : ℝ) (ν : Measure S) :
    Measurable (Function.uncurry (multiSplitDensity κ hm δ ν)) := by
  have hm_rn : Measurable fun q : S × (Fin m → S) ↦
      Kernel.rnDeriv (Kernel.const S (ENNReal.ofReal δ • ν))
        ((pathBlockKernel κ m).map (blockLast hm)) q.1 (blockLast hm q.2) :=
    (Kernel.measurable_rnDeriv _ _).comp (measurable_fst.prodMk
      ((measurable_blockLast hm).comp measurable_snd))
  exact hm_rn.min measurable_const

/-- **Minorized sub-kernel** on `Fin m → S`:
`(pathBlockKernel κ m).withDensity (min (d(δν)/d(κ^m) ∘ blockLast) 1)`. -/
def multiSplitSubKernel (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m)
    (δ : ℝ) (ν : Measure S) : Kernel S (Fin m → S) :=
  (pathBlockKernel κ m).withDensity (multiSplitDensity κ hm δ ν)

/-- The minorized sub-kernel is bounded pointwise by `pathBlockKernel κ m`. -/
lemma multiSplitSubKernel_le (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m)
    {δ : ℝ} {ν : Measure S} (x : S) :
    multiSplitSubKernel κ hm δ ν x ≤ pathBlockKernel κ m x :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [multiSplitSubKernel, Kernel.withDensity_apply' _ (measurable_multiSplitDensity κ hm δ ν)]
    calc ∫⁻ B in s, multiSplitDensity κ hm δ ν x B ∂pathBlockKernel κ m x
        ≤ ∫⁻ _ in s, 1 ∂pathBlockKernel κ m x := setLIntegral_mono' hs fun _ _ ↦ min_le_right _ _
      _ = pathBlockKernel κ m x s := by simp

/-- **Atom-branch block kernel** `S → (Fin m → S)` conditioning the next `m`-step path block on
the minorization atom (`(ENNReal.ofReal δ)⁻¹ • multiSplitSubKernel` on `C` when `0 < δ`, and
`ν.map (constBlock m)` otherwise). -/
def multiSplitTrueKernel (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m)
    {C : Set S} (hC : MeasurableSet C) (δ : ℝ) (ν : Measure S) : Kernel S (Fin m → S) :=
  iteKernel hC (if 0 < δ then smulKernel (ENNReal.ofReal δ)⁻¹ (multiSplitSubKernel κ hm δ ν)
    else Kernel.const S (ν.map (constBlock m))) (Kernel.const S (ν.map (constBlock m)))

/-- **Residual-branch block kernel** `S → (Fin m → S)` on non-atom steps
(`(1 - δ)⁻¹ • (pathBlock - sub)` on `C` when `δ < 1`, `multiSplitTrueKernel` on `C` when
`δ ≥ 1`, and `pathBlockKernel` outside `C`). -/
def multiSplitFalseKernel (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m)
    {C : Set S} (hC : MeasurableSet C) (δ : ℝ) (ν : Measure S) : Kernel S (Fin m → S) :=
  iteKernel hC (if δ < 1 then
    { toFun := fun x ↦ (ENNReal.ofReal (1 - δ))⁻¹ •
        (pathBlockKernel κ m x - multiSplitSubKernel κ hm δ ν x)
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
        have heq : (fun x : S ↦ ((ENNReal.ofReal (1 - δ))⁻¹ •
              (pathBlockKernel κ m x - multiSplitSubKernel κ hm δ ν x)) A) =
            fun x : S ↦ (ENNReal.ofReal (1 - δ))⁻¹ *
              (pathBlockKernel κ m x A - multiSplitSubKernel κ hm δ ν x A) := by
          funext x
          have hle := multiSplitSubKernel_le κ hm (δ := δ) (ν := ν) x
          have := isFiniteMeasure_of_le (pathBlockKernel κ m x) hle
          rw [_root_.smul_apply, smul_eq_mul, Measure.sub_apply hA hle]
        rw [heq]
        exact measurable_const.mul (((pathBlockKernel κ m).measurable_coe hA).sub
          ((multiSplitSubKernel κ hm δ ν).measurable_coe hA)) }
    else multiSplitTrueKernel κ hm hC δ ν) (pathBlockKernel κ m)

/-- **Multi-step Nummelin step kernel** `((Fin m → S) × Bool) → (Fin m → S)`: samples the next
`m`-step block via `multiSplitTrueKernel` when `p.2 = true` and `multiSplitFalseKernel` when
`p.2 = false`, evaluated at `blockLast hm p.1`. -/
def multiSplitStepKernel (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m)
    {C : Set S} (hC : MeasurableSet C) (δ : ℝ) (ν : Measure S) :
    Kernel ((Fin m → S) × Bool) (Fin m → S) :=
  (iteKernel ((measurableSet_singleton true).preimage measurable_snd)
    ((multiSplitTrueKernel κ hm hC δ ν).comap Prod.fst measurable_fst)
    ((multiSplitFalseKernel κ hm hC δ ν).comap Prod.fst measurable_fst)).comap
      (blockProj hm) (measurable_blockProj hm)

/-- **Multi-step Nummelin split Markov kernel** on `(Fin m → S) × Bool`:
`blockCoinKernel hC hm δ ∘ₖ multiSplitStepKernel κ hm hC δ ν`. -/
def multiSplitKernel (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m)
    {C : Set S} (hC : MeasurableSet C) (δ : ℝ) (ν : Measure S) :
    Kernel ((Fin m → S) × Bool) ((Fin m → S) × Bool) :=
  blockCoinKernel hC hm δ ∘ₖ multiSplitStepKernel κ hm hC δ ν

section MultiStepSplitAPI
variable (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m) {C : Set S}
  (hC : MeasurableSet C) {δ : ℝ} {ν : Measure S}

private lemma multiSplitSubKernel_map_blockLast (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    {x : S} (hx : x ∈ C) :
    (multiSplitSubKernel κ hm δ ν x).map (blockLast hm) = ENNReal.ofReal δ • ν := by
  have := hmin.isProbabilityMeasure
  let Kδ : Kernel S S := Kernel.const S (ENNReal.ofReal δ • ν)
  let L : Kernel S S := (pathBlockKernel κ m).map (blockLast hm)
  have hKδ_fin : IsFiniteKernel Kδ := ⟨⟨ENNReal.ofReal δ, ENNReal.ofReal_lt_top, fun _ ↦ by
    simp [Kδ, _root_.smul_apply, smul_eq_mul, measure_univ]⟩⟩
  have hL_eq : L = κ ^ m := pathBlockKernel_map_blockLast κ hm
  have hKx_le : Kδ x ≤ L x := by
    simpa only [Kδ, Kernel.const_apply, hL_eq] using hmin.smul_le hx
  have hKx_ac : Kδ x ≪ L x := Measure.absolutelyContinuous_of_le hKx_le
  have hrn_le : Kernel.rnDeriv Kδ L x ≤ᵐ[L x] 1 :=
    (Kernel.rnDeriv_eq_rnDeriv_measure (κ := Kδ) (η := L) (a := x)).le.trans
      (Measure.rnDeriv_le_one_of_le hKx_le)
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply (measurable_blockLast hm) hA, multiSplitSubKernel,
    Kernel.withDensity_apply' _ (measurable_multiSplitDensity κ hm δ ν)]
  change ∫⁻ B in blockLast hm ⁻¹' A, min (Kernel.rnDeriv Kδ L x (blockLast hm B)) 1
      ∂pathBlockKernel κ m x = Kδ x A
  rw [← setLIntegral_map hA ((Kernel.measurable_rnDeriv_right Kδ L x).min measurable_const)
      (measurable_blockLast hm), ← Kernel.map_apply (pathBlockKernel κ m) (measurable_blockLast hm)]
  have hrn_ae : (fun y ↦ min (Kernel.rnDeriv Kδ L x y) 1) =ᵐ[L x] Kernel.rnDeriv Kδ L x :=
    hrn_le.mono fun y (hy : Kernel.rnDeriv Kδ L x y ≤ (1 : S → ℝ≥0∞) y) ↦
      min_eq_left (by simpa using hy)
  change ∫⁻ y in A, min (Kernel.rnDeriv Kδ L x y) 1 ∂L x = Kδ x A
  rw [setLIntegral_congr_fun_ae hA (hrn_ae.mono fun y hy _ ↦ hy)]
  exact Kernel.setLIntegral_rnDeriv hKx_ac hA

private lemma multiSplitSubKernel_eq_pathBlock_of_delta_one
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν) (hδ1 : δ = 1) {x : S} (hx : x ∈ C) :
    multiSplitSubKernel κ hm δ ν x = pathBlockKernel κ m x := by
  have := hmin.isProbabilityMeasure
  let Kδ : Kernel S S := Kernel.const S (ENNReal.ofReal δ • ν)
  let L : Kernel S S := (pathBlockKernel κ m).map (blockLast hm)
  have hKδ_fin : IsFiniteKernel Kδ := ⟨⟨ENNReal.ofReal δ, ENNReal.ofReal_lt_top, fun _ ↦ by
    simp [Kδ, _root_.smul_apply, smul_eq_mul, measure_univ]⟩⟩
  have hL_eq : L = κ ^ m := pathBlockKernel_map_blockLast κ hm
  have hKx_le : Kδ x ≤ L x := by
    simpa only [Kδ, Kernel.const_apply, hL_eq] using hmin.smul_le hx
  have hKx_univ : Kδ x univ = L x univ := by
    simp [Kδ, hδ1, hL_eq, measure_univ]
  have hKx_eq : Kδ x = L x := Measure.ext fun A hA ↦ le_antisymm (hKx_le A) <| by
    by_contra hlt
    have h2 := hKx_le Aᶜ
    have htot : Kδ x A + Kδ x Aᶜ = L x A + L x Aᶜ := by
      rw [← measure_union disjoint_compl_right hA.compl, union_compl_self,
        ← measure_union disjoint_compl_right hA.compl, union_compl_self, hKx_univ]
    exact (lt_of_lt_of_le (ENNReal.add_lt_add_right
      (ne_top_of_le_ne_top (measure_ne_top (L x) Aᶜ) h2) (lt_of_not_ge hlt))
      (add_le_add_right h2 _)).ne htot
  have hae_L : ∀ᵐ y ∂L x, min (Kernel.rnDeriv Kδ L x y) 1 = 1 :=
    ((Kernel.rnDeriv_eq_one_iff_eq (Measure.absolutelyContinuous_of_le hKx_le)).mpr hKx_eq).mono
      fun y hy ↦ by simp [hy]
  have hae_path : ∀ᵐ B ∂pathBlockKernel κ m x,
      multiSplitDensity κ hm δ ν x B = 1 := by
    have hm1 : Measurable fun y : S ↦ min (Kernel.rnDeriv Kδ L x y) 1 :=
      (Kernel.measurable_rnDeriv_right Kδ L x).min measurable_const
    have hzero : (pathBlockKernel κ m x)
        {B | min (Kernel.rnDeriv Kδ L x (blockLast hm B)) 1 ≠ 1} = 0 := by
      change (pathBlockKernel κ m x)
        (blockLast hm ⁻¹' ((fun y : S ↦ min (Kernel.rnDeriv Kδ L x y) 1) ⁻¹' {1}ᶜ)) = 0
      rw [← Measure.map_apply (measurable_blockLast hm)
            (((measurableSet_singleton (1 : ℝ≥0∞)).compl).preimage hm1),
          ← Kernel.map_apply (pathBlockKernel κ m) (measurable_blockLast hm)]
      exact ae_iff.mp hae_L
    exact ae_iff.mpr hzero
  rw [multiSplitSubKernel, Kernel.withDensity_apply _ (measurable_multiSplitDensity κ hm δ ν),
    MeasureTheory.withDensity_congr_ae hae_path,
    show (fun _ : Fin m → S ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]

/-- On `C` when `0 < δ`, `multiSplitTrueKernel` rescales `multiSplitSubKernel` by `δ⁻¹`. -/
theorem multiSplitTrueKernel_apply_of_mem (hδ0 : 0 < δ) {x : S} (hx : x ∈ C) :
    multiSplitTrueKernel κ hm hC δ ν x =
      (ENNReal.ofReal δ)⁻¹ • multiSplitSubKernel κ hm δ ν x := by
  classical rw [multiSplitTrueKernel, iteKernel_apply, ite_eq_left hx, ite_eq_left hδ0]; rfl

/-- Outside `C`, `multiSplitTrueKernel` falls back to `ν.map (constBlock m)`. -/
theorem multiSplitTrueKernel_apply_of_notMem {x : S} (hx : x ∉ C) :
    multiSplitTrueKernel κ hm hC δ ν x = ν.map (constBlock m) := by
  classical rw [multiSplitTrueKernel, iteKernel_apply, ite_eq_right hx]; rfl

/-- When `κ ^ m` satisfies small-set minorization on `C` with `δ > 0`, `multiSplitTrueKernel` is
a Markov kernel. -/
theorem isMarkovKernel_multiSplitTrueKernel (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    (hδ0 : 0 < δ) : IsMarkovKernel (multiSplitTrueKernel κ hm hC δ ν) := by
  have := hmin.isProbabilityMeasure
  refine ⟨fun x ↦ ⟨?_⟩⟩
  by_cases hx : x ∈ C
  · rw [multiSplitTrueKernel_apply_of_mem κ hm hC hδ0 hx, _root_.smul_apply, smul_eq_mul,
      ← Set.preimage_univ (f := blockLast hm),
      ← Measure.map_apply (measurable_blockLast hm) MeasurableSet.univ,
      multiSplitSubKernel_map_blockLast κ hm hmin hx, _root_.smul_apply, smul_eq_mul, measure_univ,
      mul_one, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hδ0).ne' ENNReal.ofReal_ne_top]
  · rw [multiSplitTrueKernel_apply_of_notMem κ hm hC hx,
      Measure.map_apply (measurable_constBlock m) MeasurableSet.univ, preimage_univ, measure_univ]

@[grind =] theorem multiSplitTrueKernel_map_blockLast
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν) (hδ0 : 0 < δ) (x : S) :
    (multiSplitTrueKernel κ hm hC δ ν x).map (blockLast hm) = ν := by
  by_cases hx : x ∈ C
  · rw [multiSplitTrueKernel_apply_of_mem κ hm hC hδ0 hx,
      Measure.map_smul _ (measurable_blockLast hm).aemeasurable,
      multiSplitSubKernel_map_blockLast κ hm hmin hx, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hδ0).ne' ENNReal.ofReal_ne_top, one_smul]
  · rw [multiSplitTrueKernel_apply_of_notMem κ hm hC hx,
      Measure.map_map (measurable_blockLast hm) (measurable_constBlock m),
      show blockLast hm ∘ constBlock m = id from rfl, Measure.map_id]

/-- On `C` when `δ < 1`, `multiSplitFalseKernel` rescales `pathBlockKernel - sub` by
`(1 - δ)⁻¹`. -/
theorem multiSplitFalseKernel_apply_of_mem_of_lt {x : S} (hx : x ∈ C) (hlt : δ < 1) :
    multiSplitFalseKernel κ hm hC δ ν x = (ENNReal.ofReal (1 - δ))⁻¹ •
      (pathBlockKernel κ m x - multiSplitSubKernel κ hm δ ν x) := by
  classical rw [multiSplitFalseKernel, iteKernel_apply, ite_eq_left hx, ite_eq_left hlt]; rfl

/-- Outside `C`, `multiSplitFalseKernel` coincides with `pathBlockKernel κ m`. -/
theorem multiSplitFalseKernel_apply_of_notMem {x : S} (hx : x ∉ C) :
    multiSplitFalseKernel κ hm hC δ ν x = pathBlockKernel κ m x := by
  classical rw [multiSplitFalseKernel, iteKernel_apply, ite_eq_right hx]

/-- **Mixture decomposition on `C`**:
`δ • multiSplitTrueKernel x + (1 - δ) • multiSplitFalseKernel x = pathBlockKernel κ m x`. -/
theorem multiSplit_mixture_eq (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν) (hδ0 : 0 < δ)
    {x : S} (hx : x ∈ C) :
    ENNReal.ofReal δ • multiSplitTrueKernel κ hm hC δ ν x +
        ENNReal.ofReal (1 - δ) • multiSplitFalseKernel κ hm hC δ ν x = pathBlockKernel κ m x := by
  classical
  have := hmin.isProbabilityMeasure
  have hsub := multiSplitSubKernel_le κ hm (δ := δ) (ν := ν) x
  have hfin : IsFiniteMeasure (multiSplitSubKernel κ hm δ ν x) :=
    isFiniteMeasure_of_le (pathBlockKernel κ m x) hsub
  rw [multiSplitTrueKernel_apply_of_mem κ hm hC hδ0 hx, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hδ0).ne' ENNReal.ofReal_ne_top, one_smul]
  by_cases hlt : δ < 1
  · rw [multiSplitFalseKernel_apply_of_mem_of_lt κ hm hC hx hlt, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne' ENNReal.ofReal_ne_top,
      one_smul, add_comm, Measure.sub_add_cancel_of_le hsub]
  · have hδ1 : δ = 1 := le_antisymm (hmin.eps_le_one ⟨x, hx⟩) (not_lt.mp hlt)
    rw [show ENNReal.ofReal (1 - δ) = 0 by rw [hδ1, sub_self, ENNReal.ofReal_zero], zero_smul,
      add_zero]
    exact multiSplitSubKernel_eq_pathBlock_of_delta_one κ hm hmin hδ1 hx

/-- When `κ ^ m` satisfies small-set minorization on `C` with `δ > 0`, `multiSplitFalseKernel` is
a Markov kernel. -/
theorem isMarkovKernel_multiSplitFalseKernel (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    (hδ0 : 0 < δ) : IsMarkovKernel (multiSplitFalseKernel κ hm hC δ ν) := by
  classical
  have := isMarkovKernel_multiSplitTrueKernel κ hm hC hmin hδ0
  refine ⟨fun x ↦ ⟨?_⟩⟩
  by_cases hx : x ∈ C
  · by_cases hlt : δ < 1
    · have hsub := multiSplitSubKernel_le κ hm (δ := δ) (ν := ν) x
      have := isFiniteMeasure_of_le (pathBlockKernel κ m x) hsub
      have hsub_u : multiSplitSubKernel κ hm δ ν x univ = ENNReal.ofReal δ := by
        rw [← Set.preimage_univ (f := blockLast hm),
          ← Measure.map_apply (measurable_blockLast hm) MeasurableSet.univ,
          multiSplitSubKernel_map_blockLast κ hm hmin hx, _root_.smul_apply, smul_eq_mul,
          have := hmin.isProbabilityMeasure; measure_univ, mul_one]
      rw [multiSplitFalseKernel_apply_of_mem_of_lt κ hm hC hx hlt, _root_.smul_apply, smul_eq_mul,
        Measure.sub_apply MeasurableSet.univ hsub, measure_univ, hsub_u, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 hδ0.le,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne' ENNReal.ofReal_ne_top,
        ENNReal.ofReal_one]
    · rw [multiSplitFalseKernel, iteKernel_apply, ite_eq_left hx, ite_eq_right hlt, measure_univ]
  · rw [multiSplitFalseKernel_apply_of_notMem κ hm hC hx, measure_univ]

@[grind =] theorem multiSplitFalseKernel_map_blockLast
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν) (hδ0 : 0 < δ) (x : S) :
    (multiSplitFalseKernel κ hm hC δ ν x).map (blockLast hm) =
      nummelinResidualKernel (κ ^ m) hC δ ν hmin x := by
  classical
  have hsub := multiSplitSubKernel_le κ hm (δ := δ) (ν := ν) x
  have := isFiniteMeasure_of_le (pathBlockKernel κ m x) hsub
  have := hmin.isProbabilityMeasure
  by_cases hx : x ∈ C
  · by_cases hlt : δ < 1
    · rw [multiSplitFalseKernel_apply_of_mem_of_lt κ hm hC hx hlt,
        nummelinResidualKernel_apply_of_mem_of_lt (κ ^ m) hC hmin hx hlt]
      refine Measure.ext fun A hA ↦ ?_
      have : IsFiniteMeasure (ENNReal.ofReal δ • ν) :=
        ⟨by simp [_root_.smul_apply, smul_eq_mul, measure_univ]⟩
      rw [Measure.map_apply (measurable_blockLast hm) hA, _root_.smul_apply, smul_eq_mul,
        Measure.sub_apply (hA.preimage (measurable_blockLast hm)) hsub,
        ← Measure.map_apply (measurable_blockLast hm) hA,
        ← Measure.map_apply (measurable_blockLast hm) hA,
        multiSplitSubKernel_map_blockLast κ hm hmin hx,
        ← Kernel.map_apply (pathBlockKernel κ m) (measurable_blockLast hm),
        pathBlockKernel_map_blockLast κ hm]
      rw [_root_.smul_apply, smul_eq_mul, _root_.smul_apply, smul_eq_mul,
        Measure.sub_apply hA (hmin.smul_le hx), _root_.smul_apply, smul_eq_mul]
    · rw [multiSplitFalseKernel, iteKernel_apply, ite_eq_left hx, ite_eq_right hlt,
        multiSplitTrueKernel_map_blockLast κ hm hC hmin hδ0 x, nummelinResidualKernel_def,
        ite_eq_left hx, ite_eq_right hlt]
  · rw [multiSplitFalseKernel_apply_of_notMem κ hm hC hx,
      nummelinResidualKernel_apply_of_notMem (κ ^ m) hC hmin hx,
      ← Kernel.map_apply (pathBlockKernel κ m) (measurable_blockLast hm),
      pathBlockKernel_map_blockLast κ hm]

@[simp, grind =] theorem multiSplitStepKernel_apply_true (B : Fin m → S) :
    multiSplitStepKernel κ hm hC δ ν (B, true) =
      multiSplitTrueKernel κ hm hC δ ν (blockLast hm B) := by
  classical
  rw [multiSplitStepKernel, Kernel.comap_apply, iteKernel_apply]
  simp [blockProj_def]

@[simp, grind =] theorem multiSplitStepKernel_apply_false (B : Fin m → S) :
    multiSplitStepKernel κ hm hC δ ν (B, false) =
      multiSplitFalseKernel κ hm hC δ ν (blockLast hm B) := by
  classical
  rw [multiSplitStepKernel, Kernel.comap_apply, iteKernel_apply]
  simp [blockProj_def]

@[grind =] theorem multiSplitStepKernel_map_blockLast
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν) (hδ0 : 0 < δ)
    (p : (Fin m → S) × Bool) :
    (multiSplitStepKernel κ hm hC δ ν p).map (blockLast hm) =
      nummelinStepKernel (κ ^ m) hC δ ν hmin (blockProj hm p) := by
  rcases p with ⟨B, b⟩
  cases b
  · rw [multiSplitStepKernel_apply_false, multiSplitFalseKernel_map_blockLast κ hm hC hmin hδ0]; rfl
  · rw [multiSplitStepKernel_apply_true, multiSplitTrueKernel_map_blockLast κ hm hC hmin hδ0]; rfl

/-- When `κ ^ m` satisfies small-set minorization on `C` with `δ > 0`, `multiSplitStepKernel` is
a Markov kernel. -/
theorem isMarkovKernel_multiSplitStepKernel
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν) (hδ0 : 0 < δ) :
    IsMarkovKernel (multiSplitStepKernel κ hm hC δ ν) := by
  have := isMarkovKernel_multiSplitTrueKernel κ hm hC hmin hδ0
  have := isMarkovKernel_multiSplitFalseKernel κ hm hC hmin hδ0
  refine ⟨fun ⟨B, b⟩ ↦ ?_⟩
  cases b
  · rw [multiSplitStepKernel_apply_false]; infer_instance
  · rw [multiSplitStepKernel_apply_true]; infer_instance

/-- **Intertwining identity** on `Fin m → S`:
`multiSplitStepKernel ∘ₖ blockCoinKernel = blockStepKernel`. -/
theorem multiSplitStepKernel_comp_blockCoinKernel
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν) (hδ0 : 0 < δ) :
    multiSplitStepKernel κ hm hC δ ν ∘ₖ blockCoinKernel hC hm δ = blockStepKernel κ hm := by
  ext B A hA; rw [Kernel.comp_apply' _ _ _ hA, blockStepKernel_def, Kernel.comap_apply]
  by_cases hx : blockLast hm B ∈ C
  · rw [blockCoinKernel_apply_of_mem hC hm δ hx, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure,
      lintegral_dirac' _ ((multiSplitStepKernel κ hm hC δ ν).measurable_coe hA),
      lintegral_dirac' _ ((multiSplitStepKernel κ hm hC δ ν).measurable_coe hA),
      multiSplitStepKernel_apply_false, multiSplitStepKernel_apply_true, smul_eq_mul, smul_eq_mul,
      add_comm]
    simpa [_root_.add_apply, _root_.smul_apply, smul_eq_mul] using
      congrArg (fun μ : Measure (Fin m → S) ↦ μ A) (multiSplit_mixture_eq κ hm hC hmin hδ0 hx)
  · rw [blockCoinKernel_apply_of_notMem hC hm δ hx,
      lintegral_dirac' _ ((multiSplitStepKernel κ hm hC δ ν).measurable_coe hA),
      multiSplitStepKernel_apply_false, multiSplitFalseKernel_apply_of_notMem κ hm hC hx]

/-- Definitional expansion of `ProbabilityTheory.multiSplitKernel`. -/
theorem multiSplitKernel_def : multiSplitKernel κ hm hC δ ν =
    blockCoinKernel hC hm δ ∘ₖ multiSplitStepKernel κ hm hC δ ν := by rfl

/-- When `κ ^ m` satisfies small-set minorization on `C` with `0 < δ ≤ 1`, `multiSplitKernel` is
a Markov kernel. -/
theorem isMarkovKernel_multiSplitKernel
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsMarkovKernel (multiSplitKernel κ hm hC δ ν) := by
  have := isMarkovKernel_blockCoinKernel hC hm hδ0.le hδ1
  have := isMarkovKernel_multiSplitStepKernel κ hm hC hmin hδ0
  rw [multiSplitKernel_def]; infer_instance

/-- **Projection equivalence onto `m = 1` Nummelin split kernel of `κ ^ m`**:
pushing forward `multiSplitKernel κ hm hC δ ν p` along `blockProj hm` equals
`nummelinSplitKernel (κ ^ m) hC δ ν hmin (blockProj hm p)`. -/
@[grind =] theorem multiSplitKernel_map_blockProj
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν) (hδ0 : 0 < δ)
    (p : (Fin m → S) × Bool) :
    (multiSplitKernel κ hm hC δ ν p).map (blockProj hm) =
      nummelinSplitKernel (κ ^ m) hC δ ν hmin (blockProj hm p) := by
  rw [multiSplitKernel_def, Kernel.comp_apply, blockCoinKernel_comp_map_blockProj,
    multiSplitStepKernel_map_blockLast κ hm hC hmin hδ0, nummelinSplitKernel_def,
    Kernel.comp_apply, nummelinLiftMeasure_def]

/-- **Atom-renewal projection**: whenever `p.2 = true`, the `blockProj hm` marginal of
`multiSplitKernel κ hm hC δ ν p` equals `nummelinLiftMeasure ν hC δ`. -/
@[grind =] theorem multiSplitKernel_apply_true_map_blockProj
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν) (hδ0 : 0 < δ) (B : Fin m → S) :
    (multiSplitKernel κ hm hC δ ν (B, true)).map (blockProj hm) =
      nummelinLiftMeasure ν hC δ := by
  rw [multiSplitKernel_map_blockProj κ hm hC hmin hδ0 (B, true)]
  exact nummelinSplitKernel_apply_true (κ ^ m) hC hmin (blockLast hm B)

/-- **`blockProj`-factorization of `multiSplitKernel`**: evaluates `multiSplitKernel` through
`blockProj hm p`. -/
theorem multiSplitKernel_eq_comap_blockProj :
    multiSplitKernel κ hm hC δ ν =
      (Kernel.comap (multiSplitKernel κ hm hC δ ν)
        (fun q : S × Bool ↦ (constBlock m q.1, q.2))
        ((measurable_constBlock m).comp measurable_fst |>.prodMk measurable_snd)).comap
        (blockProj hm) (measurable_blockProj hm) := by
  classical
  have h1 : Measurable fun q : S × Bool ↦ (constBlock m q.1, q.2) :=
    (measurable_constBlock m).comp measurable_fst |>.prodMk measurable_snd
  ext p A hA
  simp only [Kernel.comap_apply, multiSplitKernel_def, Kernel.comp_apply' _ _ _ hA,
    multiSplitStepKernel, blockProj_def]
  have hf : blockLast hm (constBlock m (blockLast hm p.1)) = blockLast hm p.1 :=
    blockLast_constBlock hm _
  cases p.2 <;> simp [iteKernel_apply, hf]

end MultiStepSplitAPI
end MultiStepSplitDefs

/-! ### 3. Trajectory Projections: `m = 1` Skeleton & Exact `markovChainLaw ξ κ` Recovery -/

section TrajectoryProjections
variable {S : Type*} [MeasurableSpace S]

private lemma lintegral_blockCoinKernel_fst {C : Set S} (hC : MeasurableSet C) {m : ℕ}
    (hm : 0 < m) (δ : ℝ) (B : Fin m → S) {g : (Fin m → S) × Bool → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z, g z ∂blockCoinKernel hC hm δ B = ∫⁻ z, g (B, z.2) ∂blockCoinKernel hC hm δ B := by
  have hg' : Measurable fun z : (Fin m → S) × Bool ↦ g (B, z.2) :=
    hg.comp (measurable_const.prodMk measurable_snd)
  by_cases hx : blockLast hm B ∈ C
  · rw [blockCoinKernel_apply_of_mem hC hm δ hx, lintegral_add_measure, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ hg, lintegral_dirac' _ hg,
      lintegral_dirac' _ hg', lintegral_dirac' _ hg']
  · rw [blockCoinKernel_apply_of_notMem hC hm δ hx, lintegral_dirac' _ hg, lintegral_dirac' _ hg']

private lemma blockCoinKernel_comp_prod {C : Set S} (hC : MeasurableSet C) {m : ℕ}
    (hm : 0 < m) (δ : ℝ) (μ : Measure (Fin m → S)) {D : Set (Fin m → S)} {E : Set Bool}
    (hD : MeasurableSet D) (hE : MeasurableSet E) :
    (blockCoinKernel hC hm δ ∘ₘ μ) (D ×ˢ E) =
      ∫⁻ B in D, ((blockCoinKernel hC hm δ).map Prod.snd) B E ∂μ := by
  rw [Measure.bind_apply (hD.prod hE) (blockCoinKernel hC hm δ).aemeasurable,
    ← lintegral_indicator hD]
  refine lintegral_congr fun B ↦ ?_
  by_cases hB : B ∈ D
  · rw [indicator_of_mem hB, Kernel.map_apply _ measurable_snd, Measure.map_apply measurable_snd hE]
    have hi (b : Bool) : (D ×ˢ E).indicator (1 : (Fin m → S) × Bool → ℝ≥0∞) (B, b) =
        (Prod.snd ⁻¹' E).indicator 1 (B, b) := by by_cases hb : b ∈ E <;> simp [hB, hb]
    by_cases hxC : blockLast hm B ∈ C <;> simp [hxC, Measure.dirac_apply' _ (hD.prod hE),
      Measure.dirac_apply' _ (hE.preimage measurable_snd), hi]
  · rw [indicator_of_notMem hB]
    by_cases hxC : blockLast hm B ∈ C <;> simp [hxC, Measure.dirac_apply' _ (hD.prod hE), hB]

private lemma isFiniteMeasure_blockCoinKernel_comp {C : Set S} (hC : MeasurableSet C)
    {m : ℕ} (hm : 0 < m) (δ : ℝ) (μ : Measure (Fin m → S)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (blockCoinKernel hC hm δ ∘ₘ μ) := ⟨by
  rw [Measure.bind_apply MeasurableSet.univ (blockCoinKernel hC hm δ).aemeasurable]
  refine lt_of_le_of_lt
    (lintegral_mono (μ := μ) (g := fun _ ↦ 1 + (ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ))
      fun B ↦ ?_)
    (by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
        ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩)
        (measure_lt_top μ univ))
  by_cases hx : blockLast hm B ∈ C
  · rw [blockCoinKernel_apply_of_mem hC hm δ hx]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact le_add_self
  · rw [blockCoinKernel_apply_of_notMem hC hm δ hx, measure_univ]
    exact le_self_add⟩

/-- **Skeleton projection (`blockProj`)**: projecting the multi-step split chain started from
`blockLiftMeasure κ hC hm δ ξ` onto `(blockLast B, b)` recovers the `m = 1` Nummelin split chain of
`κ ^ m` started from `nummelinLiftMeasure ((κ ^ (m - 1)) ∘ₘ ξ) hC δ`. -/
theorem markovChainLaw_multiSplitKernel_map_blockProj [MeasurableSpace.CountablyGenerated S]
    (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m) {C : Set S}
    (hC : MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    [IsMarkovKernel (multiSplitKernel κ hm hC δ ν)]
    [IsMarkovKernel (nummelinSplitKernel (κ ^ m) hC δ ν hmin)]
    (ξ : Measure S) [IsFiniteMeasure ξ] :
    (markovChainLaw (blockLiftMeasure κ hC hm δ ξ) (multiSplitKernel κ hm hC δ ν)).map
        (fun V q ↦ blockProj hm (V q)) =
      markovChainLaw (nummelinLiftMeasure ((κ ^ (m - 1)) ∘ₘ ξ) hC δ)
        (nummelinSplitKernel (κ ^ m) hC δ ν hmin) := by
  have : IsFiniteMeasure (blockLiftMeasure κ hC hm δ ξ) := by
    rw [blockLiftMeasure_def]; exact isFiniteMeasure_blockCoinKernel_comp hC hm δ _
  rw [Measure.markovChainLaw_map_comp _ _ _ (measurable_blockProj hm)
      (fun p ↦ multiSplitKernel_map_blockProj κ hm hC hmin hδ0 p),
    blockLiftMeasure_map_blockProj]

/-- **Reference-measure skeleton projection (`refBlockNuMeasure`)**: starting from
`refBlockNuMeasure hC hm δ ν`, projecting onto `(blockLast B, b)` recovers the `m = 1` split chain
of `κ ^ m` started from `nummelinLiftMeasure ν hC δ`. -/
theorem markovChainLaw_multiSplitKernel_refBlockNu_map_blockProj
    [MeasurableSpace.CountablyGenerated S] (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ}
    (hm : 0 < m) {C : Set S} (hC : MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    [IsMarkovKernel (multiSplitKernel κ hm hC δ ν)]
    [IsMarkovKernel (nummelinSplitKernel (κ ^ m) hC δ ν hmin)] :
    (markovChainLaw (refBlockNuMeasure hC hm δ ν) (multiSplitKernel κ hm hC δ ν)).map
        (fun V q ↦ blockProj hm (V q)) =
      markovChainLaw (nummelinLiftMeasure ν hC δ)
        (nummelinSplitKernel (κ ^ m) hC δ ν hmin) := by
  have := hmin.isProbabilityMeasure
  have : IsFiniteMeasure (refBlockNuMeasure hC hm δ ν) := by
    rw [refBlockNuMeasure_def]; exact isFiniteMeasure_blockCoinKernel_comp hC hm δ _
  rw [Measure.markovChainLaw_map_comp _ _ _ (measurable_blockProj hm)
      (fun p ↦ multiSplitKernel_map_blockProj κ hm hC hmin hδ0 p),
    refBlockNuMeasure_map_blockProj]

/-- **Block-coordinate marginal**: dropping the coin flags of the multi-step split chain started
from `blockCoinKernel hC hm δ ∘ₘ μ_B` recovers `markovChainLaw μ_B (blockStepKernel κ hm)`. -/
theorem markovChainLaw_multiSplitKernel_map_fst [MeasurableSpace.CountablyGenerated S]
    (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m) {C : Set S}
    (hC : MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    [IsMarkovKernel (multiSplitKernel κ hm hC δ ν)] (μB : Measure (Fin m → S))
    [IsFiniteMeasure μB] :
    (markovChainLaw (blockCoinKernel hC hm δ ∘ₘ μB) (multiSplitKernel κ hm hC δ ν)).map
        (fun V q ↦ (V q).1) = markovChainLaw μB (blockStepKernel κ hm) := by
  have := isMarkovKernel_blockCoinKernel hC hm hδ0.le hδ1
  have : IsFiniteMeasure (blockCoinKernel hC hm δ ∘ₘ μB) := inferInstance
  set K := multiSplitKernel κ hm hC δ ν
  set P := markovChainLaw (blockCoinKernel hC hm δ ∘ₘ μB) K
  set Φ := (blockCoinKernel hC hm δ).map Prod.snd
  have hc_fst (μ : Measure (Fin m → S)) : (blockCoinKernel hC hm δ ∘ₘ μ).map Prod.fst = μ := by
    rw [Measure.map_comp _ _ measurable_fst]
    refine Measure.ext fun A hA ↦ ?_; rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
    simp_rw [Kernel.map_apply _ measurable_fst, blockCoinKernel_map_fst hC hm hδ0.le hδ1]
    rw [← Measure.bind_apply hA Measure.measurable_dirac.aemeasurable, Measure.bind_dirac]
  have hpc (n : ℕ) : P.map (fun V ↦ ((fun i : Fin (n + 1) ↦ (V i.1).1), (V n).2)) =
      (P.map fun V (i : Fin (n + 1)) ↦ (V i.1).1) ⊗ₘ
        Φ.comap (fun w : Fin (n + 1) → Fin m → S ↦ w (Fin.last n)) (measurable_pi_apply _) := by
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    let pre : (ℕ → (Fin m → S) × Bool) → (Fin (n + 1) → Fin m → S) := fun V i ↦ (V i.1).1
    have hpre : Measurable pre :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)
    have hpair : Measurable fun V ↦ (pre V, (V n).2) :=
      hpre.prodMk (measurable_snd.comp (measurable_pi_apply n))
    rw [Measure.map_apply hpair (hA.prod hB), Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (Kernel.measurable_coe _ hB) hpre]
    cases n with
    | zero =>
      let e0 : (Fin m → S) → (Fin 1 → Fin m → S) := fun b _ ↦ b
      have hAe0 : MeasurableSet (e0 ⁻¹' A) :=
        hA.preimage (measurable_pi_iff.mpr fun _ ↦ measurable_id)
      have hev0 : Measurable fun V : ℕ → (Fin m → S) × Bool ↦ V 0 := measurable_pi_apply 0
      rw [show (fun V ↦ (pre V, (V 0).2)) ⁻¹' (A ×ˢ B) = (fun V ↦ V 0) ⁻¹' ((e0 ⁻¹' A) ×ˢ B) by
            ext V; simp [pre, e0],
        ← Measure.map_apply hev0 (hAe0.prod hB), markovChainLaw_map_eval_zero,
        blockCoinKernel_comp_prod hC hm δ μB hAe0 hB]
      change _ = ∫⁻ V in pre ⁻¹' A, (((fun a ↦ Φ a B) ∘ Prod.fst) (V 0)) ∂P
      rw [show pre ⁻¹' A = (fun V : ℕ → (Fin m → S) × Bool ↦ V 0) ⁻¹' (Prod.fst ⁻¹' (e0 ⁻¹' A)) by
            ext V; simp [pre, e0],
        ← setLIntegral_map (hAe0.preimage measurable_fst)
          ((Φ.measurable_coe hB).comp measurable_fst) hev0, markovChainLaw_map_eval_zero]
      change _ = ∫⁻ y in Prod.fst ⁻¹' (e0 ⁻¹' A), Φ y.1 B ∂(blockCoinKernel hC hm δ ∘ₘ μB)
      rw [← setLIntegral_map hAe0 (Φ.measurable_coe hB) measurable_fst, hc_fst]
    | succ n =>
      let sn : (Fin (n + 1) → (Fin m → S) × Bool) × ((Fin m → S) × Bool) →
          (Fin (n + 2) → Fin m → S) :=
        fun q ↦ Fin.snoc (α := fun _ ↦ Fin m → S) (fun i : Fin (n + 1) ↦ (q.1 i).1) q.2.1
      have hsn_m : Measurable sn := measurable_pi_iff.mpr fun i ↦
        Fin.lastCases (motive := fun i ↦ Measurable fun q ↦ sn q i)
          (by rw [show (fun q ↦ sn q (Fin.last (n + 1))) = Prod.fst ∘ Prod.snd from
              funext fun _ ↦ Fin.snoc_last _ _]; exact measurable_fst.comp measurable_snd)
          (fun j ↦ by
            rw [show (fun q ↦ sn q j.castSucc) = Prod.fst ∘ (fun w ↦ w j) ∘ Prod.fst from
              funext fun _ ↦ Fin.snoc_castSucc _ _ _]
            exact measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)) i
      have hsn_eq (V : ℕ → (Fin m → S) × Bool) :
          sn ((fun i : Fin (n + 1) ↦ V i.1), V (n + 1)) = pre V := by
        funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [sn, pre]
      let pref : (ℕ → (Fin m → S) × Bool) →
          (Fin (n + 1) → (Fin m → S) × Bool) × ((Fin m → S) × Bool) :=
        fun V ↦ ((fun i : Fin (n + 1) ↦ V i.1), V (n + 1))
      have hpref_m : Measurable pref :=
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk (measurable_pi_apply (n + 1))
      have hQ : MeasurableSet (sn ⁻¹' A ∩ (fun q ↦ q.2.2) ⁻¹' B) :=
        (hA.preimage hsn_m).inter (hB.preimage (measurable_snd.comp measurable_snd))
      have hG : Measurable fun q : (Fin (n + 1) → (Fin m → S) × Bool) × ((Fin m → S) × Bool) ↦
          (sn ⁻¹' A).indicator (fun q' ↦ Φ q'.2.1 B) q :=
        ((Φ.measurable_coe hB).comp (measurable_fst.comp measurable_snd)).indicator
          (hA.preimage hsn_m)
      rw [show (fun V ↦ (pre V, (V (n + 1)).2)) ⁻¹' (A ×ˢ B) =
            pref ⁻¹' (sn ⁻¹' A ∩ (fun q ↦ q.2.2) ⁻¹' B) by ext V; simp [pref, hsn_eq],
        ← Measure.map_apply hpref_m hQ, markovChainLaw_map_prefix_succ_eq_compProd,
        Measure.compProd_apply hQ]
      have hR : ∫⁻ V in pre ⁻¹' A,
            (Φ.comap (fun w : Fin (n + 2) → Fin m → S ↦ w (Fin.last (n + 1)))
              (measurable_pi_apply _)) (pre V) B ∂P =
          ∫⁻ q, (sn ⁻¹' A).indicator (fun q' ↦ Φ q'.2.1 B) q ∂(P.map pref) := by
        rw [lintegral_map hG hpref_m, ← lintegral_indicator (hA.preimage hpre)]
        refine lintegral_congr fun V ↦ ?_
        have hmem_iff : pref V ∈ sn ⁻¹' A ↔ V ∈ pre ⁻¹' A := by simp [pref, hsn_eq]
        by_cases hm' : V ∈ pre ⁻¹' A
        · rw [indicator_of_mem hm', indicator_of_mem (hmem_iff.mpr hm')]; rfl
        · rw [indicator_of_notMem hm', indicator_of_notMem (mt hmem_iff.mp hm')]
      rw [hR, markovChainLaw_map_prefix_succ_eq_compProd, Measure.lintegral_compProd hG]
      refine lintegral_congr fun w ↦ ?_; simp only [Kernel.comap_apply]
      set Aw : Set (Fin m → S) :=
        {y | Fin.snoc (α := fun _ ↦ Fin m → S) (fun i : Fin (n + 1) ↦ (w i).1) y ∈ A}
      have hAw : MeasurableSet Aw := hA.preimage (measurable_pi_iff.mpr fun i ↦
        Fin.lastCases (motive := fun i ↦ Measurable fun y : Fin m → S ↦
            Fin.snoc (α := fun _ ↦ Fin m → S) (fun j : Fin (n + 1) ↦ (w j).1) y i)
          (by simp only [Fin.snoc_last]; exact measurable_id)
          (fun _ ↦ by simp only [Fin.snoc_castSucc]; exact measurable_const) i)
      have hK_eq : K (w (Fin.last n)) =
          blockCoinKernel hC hm δ ∘ₘ multiSplitStepKernel κ hm hC δ ν (w (Fin.last n)) := rfl
      rw [show Prod.mk w ⁻¹' (sn ⁻¹' A ∩ (fun q ↦ q.2.2) ⁻¹' B) = Aw ×ˢ B by
            ext ⟨_, _⟩; simp [Aw, sn],
        hK_eq, blockCoinKernel_comp_prod hC hm δ _ hAw hB]
      conv_lhs =>
        rw [← hc_fst (multiSplitStepKernel κ hm hC δ ν (w (Fin.last n))),
          setLIntegral_map hAw (Φ.measurable_coe hB) measurable_fst,
          ← lintegral_indicator (hAw.preimage measurable_fst)]
      refine lintegral_congr fun b ↦ ?_
      have hb_iff : (w, b) ∈ sn ⁻¹' A ↔ b ∈ Prod.fst ⁻¹' Aw := Iff.rfl
      by_cases hb : b ∈ Prod.fst ⁻¹' Aw
      · rw [indicator_of_mem hb, indicator_of_mem (hb_iff.mpr hb)]
      · rw [indicator_of_notMem hb, indicator_of_notMem (mt hb_iff.mp hb)]
  let π₁ : (ℕ → (Fin m → S) × Bool) → (ℕ → Fin m → S) := fun V k ↦ (V k).1
  have hπ₁ : Measurable π₁ :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  refine Measure.eq_markovChainLaw μB (blockStepKernel κ hm) ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hπ₁,
      show (fun x : ℕ → Fin m → S ↦ x 0) ∘ π₁ = Prod.fst ∘ (fun V ↦ V 0) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply 0),
      markovChainLaw_map_eval_zero, hc_fst]
  · refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    let preS : (ℕ → Fin m → S) → (Fin (n + 1) → Fin m → S) := fun x i ↦ x i.1
    have hpreS : Measurable preS := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    let preP : (ℕ → (Fin m → S) × Bool) → (Fin (n + 1) → Fin m → S) := fun V i ↦ (V i.1).1
    have hpreP : Measurable preP :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)
    have hpairP : Measurable fun V ↦ (preP V, (V n).2) :=
      hpreP.prodMk (measurable_snd.comp (measurable_pi_apply n))
    rw [Measure.map_map (hpreS.prodMk (measurable_pi_apply (n + 1))) hπ₁,
      Measure.map_map hpreS hπ₁, Measure.map_apply
        ((hpreS.prodMk (measurable_pi_apply (n + 1))).comp hπ₁) (hA.prod hB),
      Measure.compProd_apply_prod hA hB]
    have hpiLE : MeasurableSet[Filtration.piLE n] (preP ⁻¹' A) := by
      rw [Filtration.piLE_eq_comap_prefix]
      exact ⟨(fun (w : Fin (n + 1) → (Fin m → S) × Bool) i ↦ (w i).1) ⁻¹' A,
        hA.preimage (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)),
        rfl⟩
    rw [show ((fun x : ℕ → Fin m → S ↦ (preS x, x (n + 1))) ∘ π₁) ⁻¹' (A ×ˢ B) =
        preP ⁻¹' A ∩ (fun V ↦ V (n + 1)) ⁻¹' (Prod.fst ⁻¹' B) from rfl,
      Measure.markovChainLaw_inter_preimage_eval_succ (blockCoinKernel hC hm δ ∘ₘ μB) K n
        hpiLE (hB.preimage measurable_fst)]
    have hKfst (p : (Fin m → S) × Bool) :
        K p (Prod.fst ⁻¹' B) = multiSplitStepKernel κ hm hC δ ν p B := by
      rw [← Measure.map_apply measurable_fst hB]
      change (blockCoinKernel hC hm δ ∘ₘ multiSplitStepKernel κ hm hC δ ν p).map Prod.fst B = _
      rw [hc_fst]
    simp_rw [hKfst]
    have hsp : Measurable fun q : (Fin (n + 1) → Fin m → S) × Bool ↦
        multiSplitStepKernel κ hm hC δ ν (q.1 (Fin.last n), q.2) B :=
      ((multiSplitStepKernel κ hm hC δ ν).measurable_coe hB).comp
        (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd)
    have hlhs : ∫⁻ V in preP ⁻¹' A, multiSplitStepKernel κ hm hC δ ν (V n) B ∂P =
        ∫⁻ q in A ×ˢ univ, multiSplitStepKernel κ hm hC δ ν (q.1 (Fin.last n), q.2) B
          ∂(P.map fun V ↦ (preP V, (V n).2)) := by
      rw [setLIntegral_map (hA.prod .univ) hsp hpairP,
        show (fun V ↦ (preP V, (V n).2)) ⁻¹' (A ×ˢ univ) = preP ⁻¹' A by ext V; simp]
      exact setLIntegral_congr_fun (hA.preimage hpreP) fun V _ ↦ by simp [preP]
    rw [hlhs, hpc n, Measure.setLIntegral_compProd hsp hA MeasurableSet.univ]
    change ∫⁻ w in A, _ ∂(P.map preP) = ∫⁻ w in A, _ ∂(P.map preP)
    refine setLIntegral_congr_fun hA fun w _ ↦ ?_
    have hm_b : Measurable fun b : Bool ↦
        multiSplitStepKernel κ hm hC δ ν (w (Fin.last n), b) B :=
      ((multiSplitStepKernel κ hm hC δ ν).measurable_coe hB).comp
        (measurable_const.prodMk measurable_id)
    dsimp only [Φ]
    rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.map_apply _ measurable_snd,
      setLIntegral_univ, lintegral_map hm_b measurable_snd]
    have hcs := congrArg (fun η : Kernel (Fin m → S) (Fin m → S) ↦ η (w (Fin.last n)) B)
      (multiSplitStepKernel_comp_blockCoinKernel κ hm hC hmin hδ0)
    rw [Kernel.comp_apply' _ _ _ hB] at hcs
    rw [← hcs, lintegral_blockCoinKernel_fst hC hm δ (w (Fin.last n))
      ((multiSplitStepKernel κ hm hC δ ν).measurable_coe hB)]

private def gluePrefix {m : ℕ} (hm : 0 < m) (Q : ℕ) :
    (Fin (Q + 1) → Fin m → S) → (Fin ((Q + 1) * m) → S) :=
  fun w i ↦ w ⟨i.1 / m, Nat.div_lt_of_lt_mul (mul_comm (Q + 1) m ▸ i.isLt)⟩
    ⟨i.1 % m, Nat.mod_lt i.1 hm⟩

private lemma measurable_gluePrefix {m : ℕ} (hm : 0 < m) (Q : ℕ) :
    Measurable (gluePrefix (S := S) hm Q) :=
  measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply _)

private def concatBlock (Q m : ℕ) :
    (Fin ((Q + 1) * m) → S) × (Fin m → S) → (Fin ((Q + 2) * m) → S) :=
  fun q i ↦ if h : i.1 < (Q + 1) * m then q.1 ⟨i.1, h⟩
    else q.2 ⟨i.1 - (Q + 1) * m, by
      have hlt : i.1 < (Q + 1) * m + m := by rw [← Nat.succ_mul]; exact i.isLt
      omega⟩

private lemma measurable_concatBlock (Q m : ℕ) :
    Measurable (concatBlock (S := S) Q m) :=
  measurable_pi_iff.mpr fun i ↦ by
    by_cases h : i.1 < (Q + 1) * m
    · simp only [concatBlock, dite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [concatBlock, dite_eq_right h]
      exact (measurable_pi_apply _).comp measurable_snd

private lemma map_prodMap_id_compProd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    {f : β → γ} (hf : Measurable f) :
    (μ ⊗ₘ κ).map (Prod.map id f) = μ ⊗ₘ (κ.map f) := by
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply (measurable_id.prodMap hf) (hA.prod hB),
    show Prod.map id f ⁻¹' (A ×ˢ B) = A ×ˢ (f ⁻¹' B) by ext; simp,
    Measure.compProd_apply_prod hA (hB.preimage hf), Measure.compProd_apply_prod hA hB]
  exact setLIntegral_congr_fun hA fun a _ ↦ (Kernel.map_apply' κ hf a hB).symm

/-- Flattening `markovChainLaw (initBlockKernel κ m ∘ₘ ξ) (blockStepKernel κ hm)` recovers
`markovChainLaw ξ κ` exactly. -/
theorem markovChainLaw_blockStepKernel_map_flatten (κ : Kernel S S) [IsMarkovKernel κ]
    {m : ℕ} (hm : 0 < m) (ξ : Measure S) [IsFiniteMeasure ξ] :
    (markovChainLaw (initBlockKernel κ m ∘ₘ ξ) (blockStepKernel κ hm)).map
        (fun W i ↦ W (i / m) ⟨i % m, Nat.mod_lt i hm⟩) = markovChainLaw ξ κ := by
  let fl : (ℕ → Fin m → S) → (ℕ → S) := fun W i ↦ W (i / m) ⟨i % m, Nat.mod_lt i hm⟩
  have hfl : Measurable fl :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp (measurable_pi_apply (i / m))
  let PB := markovChainLaw (initBlockKernel κ m ∘ₘ ξ) (blockStepKernel κ hm)
  let PS := markovChainLaw ξ κ
  have hblk (Q : ℕ) :
      PB.map (prefixProj S ((Q + 1) * m) ∘ fl) = PS.map (prefixProj S ((Q + 1) * m)) := by
    induction Q with
    | zero =>
      let reidx : (Fin m → S) → (Fin (1 * m) → S) :=
        fun w i ↦ w ⟨i.1, by simpa only [Nat.one_mul] using i.isLt⟩
      have hre : Measurable reidx := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      have hcB : prefixProj S (1 * m) ∘ fl = reidx ∘ fun W : ℕ → Fin m → S ↦ W 0 := by
        funext W i
        have hi : i.1 < m := by simpa only [Nat.one_mul] using i.isLt
        simp [prefixProj_apply, fl, reidx, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      have hcS : prefixProj S (1 * m) = reidx ∘ fun (ω : ℕ → S) (i : Fin m) ↦ ω i.1 := by
        funext ω i; simp [prefixProj_apply, reidx]
      have hpf : Measurable fun (ω : ℕ → S) (i : Fin m) ↦ ω i.1 :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
      dsimp only [PS]
      rw [hcB, ← Measure.map_map hre (measurable_pi_apply 0), markovChainLaw_map_eval_zero,
        initBlockKernel_def, hcS, ← Measure.map_map hre hpf,
        Measure.markovChainLaw_eq_comp ξ κ, Measure.map_comp _ _ hre,
        Measure.map_comp _ _ hpf, Measure.map_comp _ _ hre]
    | succ Q ih =>
      have hg_eq : prefixProj S ((Q + 1) * m) ∘ fl =
          gluePrefix hm Q ∘ prefixProj (Fin m → S) (Q + 1) := by
        funext W i; simp [prefixProj_apply, fl, gluePrefix]
      have hid_last (w : Fin (Q + 1) → Fin m → S) :
          blockLast hm (w (Fin.last Q)) = (gluePrefix hm Q w)
            ⟨(Q + 1) * m - 1, Nat.sub_lt (Nat.mul_pos (Nat.succ_pos Q) hm) zero_lt_one⟩ := by
        have hdiv : ((Q + 1) * m - 1) / m = Q := by
          rw [show (Q + 1) * m - 1 = Q * m + (m - 1) by rw [Nat.succ_mul]; omega, Nat.add_comm,
            Nat.mul_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (Nat.sub_lt hm zero_lt_one),
            zero_add]
        have hmod : ((Q + 1) * m - 1) % m = m - 1 := by
          rw [show (Q + 1) * m - 1 = Q * m + (m - 1) by rw [Nat.succ_mul]; omega, Nat.add_comm,
            Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.sub_lt hm zero_lt_one)]
        simp [gluePrefix, blockLast_def, hdiv, hmod]; rfl
      let len := (Q + 1) * m
      let t := len - 1
      have hlen_t : len = t + 1 := (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos Q) hm)).symm
      have hev : Measurable fun u : Fin len → S ↦
          u ⟨len - 1, Nat.sub_lt (Nat.mul_pos (Nat.succ_pos Q) hm) zero_lt_one⟩ :=
        measurable_pi_apply _
      have hB_succ :
          PB.map (fun W ↦ (gluePrefix hm Q (prefixProj (Fin m → S) (Q + 1) W), W (Q + 1))) =
            (PS.map (prefixProj S len)) ⊗ₘ (pathBlockKernel κ m).comap
              (fun u : Fin len → S ↦
                u ⟨len - 1, Nat.sub_lt (Nat.mul_pos (Nat.succ_pos Q) hm) zero_lt_one⟩) hev := by
        have hm_p : Measurable fun W : ℕ → Fin m → S ↦
            ((fun i : Fin (Q + 1) ↦ W i.1), W (Q + 1)) :=
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
            (measurable_pi_apply (Q + 1))
        have hc : (fun W : ℕ → Fin m → S ↦
              (gluePrefix hm Q (prefixProj (Fin m → S) (Q + 1) W), W (Q + 1))) =
            Prod.map (gluePrefix hm Q) id ∘
              (fun W ↦ ((fun i : Fin (Q + 1) ↦ W i.1), W (Q + 1))) := rfl
        have hker : (blockStepKernel κ hm).comap
              (fun w : Fin (Q + 1) → Fin m → S ↦ w (Fin.last Q)) (measurable_pi_apply _) =
            ((pathBlockKernel κ m).comap
              (fun u : Fin len → S ↦ u ⟨len - 1, Nat.sub_lt (Nat.mul_pos (Nat.succ_pos Q) hm)
                zero_lt_one⟩) hev).comap (gluePrefix hm Q) (measurable_gluePrefix hm Q) := by
          ext1 w; simp only [Kernel.comap_apply, blockStepKernel_def, hid_last w]; rfl
        rw [hc, ← Measure.map_map ((measurable_gluePrefix hm Q).prodMap measurable_id) hm_p,
          markovChainLaw_map_prefix_succ_eq_compProd, hker,
          Measure.map_prodMap_compProd_comap _ _ (measurable_gluePrefix hm Q),
          show (fun W : ℕ → Fin m → S ↦ fun i : Fin (Q + 1) ↦ W i.1) =
            prefixProj (Fin m → S) (Q + 1) from rfl,
          Measure.map_map (measurable_gluePrefix hm Q) (measurable_prefixProj (Q + 1)),
          ← hg_eq, ih]
      have hS_succ : PS.map (fun ω ↦ (prefixProj S len ω, fun i : Fin m ↦ ω (len + i.1))) =
          (PS.map (prefixProj S len)) ⊗ₘ (pathBlockKernel κ m).comap
            (fun u : Fin len → S ↦
              u ⟨len - 1, Nat.sub_lt (Nat.mul_pos (Nat.succ_pos Q) hm) zero_lt_one⟩) hev := by
        let castFin : (Fin (t + 1) → S) → (Fin len → S) := fun w i ↦ w ⟨i.1, hlen_t ▸ i.isLt⟩
        have hcastFin : Measurable castFin :=
          measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
        let stepM : (ℕ → S) → (Fin m → S) := fun w i ↦ w (i.1 + 1)
        have hstepM : Measurable stepM :=
          measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i.1 + 1)
        have hm_l : Measurable fun ω : ℕ → S ↦ ((fun i : Fin (t + 1) ↦ ω i.1), (shift S)^[t] ω) :=
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
            (measurable_shift_iterate t)
        have hm_cast : Measurable fun ω : ℕ → S ↦ (prefixProj S len ω, (shift S)^[t] ω) :=
          (measurable_prefixProj len).prodMk (measurable_shift_iterate t)
        have hc1 : (fun ω : ℕ → S ↦ (prefixProj S len ω, (shift S)^[t] ω)) =
            Prod.map castFin id ∘ (fun ω ↦ ((fun i : Fin (t + 1) ↦ ω i.1), (shift S)^[t] ω)) := by
          funext ω; exact Prod.ext (funext fun _ ↦ rfl) rfl
        have hc2 : (fun ω : ℕ → S ↦ (prefixProj S len ω, fun i : Fin m ↦ ω (len + i.1))) =
            Prod.map id stepM ∘ (fun ω ↦ (prefixProj S len ω, (shift S)^[t] ω)) := by
          funext ω; refine Prod.ext rfl (funext fun i ↦ ?_)
          simp only [Function.comp_apply, Prod.map_apply, id_eq, stepM, shift_iterate_apply]
          congr 1; omega
        have hker : κ.markovChainKernel.comap (fun w : Fin (t + 1) → S ↦ w (Fin.last t))
              (measurable_pi_apply _) =
            (κ.markovChainKernel.comap (fun u : Fin len → S ↦
                u ⟨len - 1, Nat.sub_lt (Nat.mul_pos (Nat.succ_pos Q) hm) zero_lt_one⟩) hev).comap
              castFin hcastFin := by
          ext1 w; simp only [Kernel.comap_apply, castFin]; congr 2
        have hstep_base :
            PS.map (fun ω ↦ (prefixProj S len ω, (shift S)^[t] ω)) =
              (PS.map (prefixProj S len)) ⊗ₘ κ.markovChainKernel.comap
                (fun u : Fin len → S ↦
                  u ⟨len - 1, Nat.sub_lt (Nat.mul_pos (Nat.succ_pos Q) hm) zero_lt_one⟩) hev := by
          rw [hc1, ← Measure.map_map (hcastFin.prodMap measurable_id) hm_l,
            Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd ξ κ t, hker,
            Measure.map_prodMap_compProd_comap _ _ hcastFin,
            Measure.map_map hcastFin (by fun_prop)]
          rfl
        rw [hc2, ← Measure.map_map (measurable_id.prodMap hstepM) hm_cast, hstep_base,
          map_prodMap_id_compProd _ _ hstepM, ← Kernel.comap_map_comm _ hev hstepM]
        rfl
      have hmB_pair : Measurable fun W : ℕ → Fin m → S ↦
          (gluePrefix hm Q (prefixProj (Fin m → S) (Q + 1) W), W (Q + 1)) :=
        ((measurable_gluePrefix hm Q).comp (measurable_prefixProj (Q + 1))).prodMk
          (measurable_pi_apply (Q + 1))
      have hmS_pair : Measurable fun ω : ℕ → S ↦
          (prefixProj S len ω, fun i : Fin m ↦ ω (len + i.1)) :=
        (measurable_prefixProj len).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
      have heqB : prefixProj S ((Q + 2) * m) ∘ fl =
          concatBlock Q m ∘ fun W ↦
            (gluePrefix hm Q (prefixProj (Fin m → S) (Q + 1) W), W (Q + 1)) := by
        funext W i; simp only [Function.comp_apply, prefixProj_apply, fl, concatBlock]
        by_cases h : i.1 < (Q + 1) * m
        · simp [dite_eq_left h, gluePrefix, prefixProj_apply]
        · have hdiv : i.1 / m = Q + 1 := by
            have h1 : Q + 1 ≤ i.1 / m := (Nat.le_div_iff_mul_le hm).mpr (not_lt.mp h)
            have h2 : i.1 / m < Q + 2 :=
              Nat.div_lt_of_lt_mul (mul_comm (Q + 2) m ▸ i.isLt)
            omega
          have hmod : i.1 % m = i.1 - (Q + 1) * m := by
            have := Nat.div_add_mod i.1 m
            rw [hdiv, mul_comm m (Q + 1)] at this
            omega
          simp [dite_eq_right h, hdiv, hmod]
      have heqS : prefixProj S ((Q + 2) * m) =
          concatBlock Q m ∘ fun ω ↦ (prefixProj S len ω, fun i : Fin m ↦ ω (len + i.1)) := by
        funext ω i; simp only [Function.comp_apply, prefixProj_apply, concatBlock, len]
        by_cases h : i.1 < (Q + 1) * m
        · simp [dite_eq_left h]
        · simp only [dite_eq_right h]; congr 1; omega
      rw [heqB, heqS, ← Measure.map_map (measurable_concatBlock Q m) hmB_pair,
        ← Measure.map_map (measurable_concatBlock Q m) hmS_pair, hB_succ, hS_succ]
  refine measure_eq_of_prefixProj_map_eq fun k ↦ ?_
  have hk_le : k ≤ (k + 1) * m :=
    le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_right (k + 1) hm)
  let truncK : (Fin ((k + 1) * m) → S) → (Fin k → S) :=
    fun w i ↦ w ⟨i.1, lt_of_lt_of_le i.isLt hk_le⟩
  have htruncK : Measurable truncK := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hcomp : prefixProj S k = truncK ∘ prefixProj S ((k + 1) * m) := rfl
  rw [Measure.map_map (measurable_prefixProj k) hfl, hcomp, Function.comp_assoc,
    ← Measure.map_map htruncK ((measurable_prefixProj ((k + 1) * m)).comp hfl), hblk k,
    Measure.map_map htruncK (measurable_prefixProj ((k + 1) * m))]

/-- **Exact trajectory recovery (P1)**: flattening the multi-step split chain started from
`blockLiftMeasure κ hC hm δ ξ` along `flattenBlock hm` recovers `markovChainLaw ξ κ` exactly. -/
theorem markovChainLaw_multiSplitKernel_map_flattenBlock [MeasurableSpace.CountablyGenerated S]
    (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m) {C : Set S}
    (hC : MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    [IsMarkovKernel (multiSplitKernel κ hm hC δ ν)]
    (ξ : Measure S) [IsFiniteMeasure ξ] :
    (markovChainLaw (blockLiftMeasure κ hC hm δ ξ) (multiSplitKernel κ hm hC δ ν)).map
        (flattenBlock hm) = markovChainLaw ξ κ := by
  have hfl : Measurable fun (W : ℕ → Fin m → S) (i : ℕ) ↦ W (i / m) ⟨i % m, Nat.mod_lt i hm⟩ :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp (measurable_pi_apply (i / m))
  have h1 : Measurable fun (V : ℕ → (Fin m → S) × Bool) (q : ℕ) ↦ (V q).1 :=
    measurable_pi_iff.mpr fun q ↦ measurable_fst.comp (measurable_pi_apply q)
  have hcomp : flattenBlock (S := S) hm =
      (fun (W : ℕ → Fin m → S) (i : ℕ) ↦ W (i / m) ⟨i % m, Nat.mod_lt i hm⟩) ∘
        (fun V q ↦ (V q).1) := rfl
  have : IsFiniteMeasure (initBlockKernel κ m ∘ₘ ξ) := inferInstance
  rw [hcomp, ← Measure.map_map hfl h1, blockLiftMeasure_def,
    markovChainLaw_multiSplitKernel_map_fst κ hm hC hδ0 hδ1 hmin _,
    markovChainLaw_blockStepKernel_map_flatten κ hm ξ]

end TrajectoryProjections

end ProbabilityTheory
