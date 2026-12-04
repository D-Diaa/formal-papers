module

public import PaperLib.Dynamics.Nonautonomous.BackwardContraction.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Topology.CompactOpen

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Forward–Backward Distributional Duality and Markov Stationarity for Random Operators

This module establishes the distributional equivalence between forward and backward trajectories
of independent and identically distributed random operators, weak convergence of forward iterates to
the law of the almost-sure backward limit, and invariance of that limit law under the forward
Markov transition kernel:

1. **Finite-sequence fold and index-reversal identity**
   (`PaperLib.ProbabilityTheory.evalFinSeq`,
   `PaperLib.ProbabilityTheory.identDistrib_forwardSeqIter_backwardSeqIter`,
   `PaperLib.ProbabilityTheory.map_forwardSeqIter_eq_map_backwardSeqIter`): for an i.i.d. sequence
   of random operators `T : ℕ → 𝒳 → F` acting measurably on `Ω`, reversing the finite tuple
   `(T_0, …, T_{n-1})` preserves the joint product law, so `PaperLib.Dynamics.forwardSeqIter` and
   `PaperLib.Dynamics.backwardSeqIter` have the exact same distribution at every step `n`.
2. **Convergence in distribution of forward iterates**
   (`PaperLib.ProbabilityTheory.tendsto_law_forwardSeqIter_of_ae_tendsto_backwardSeqIter`,
   `PaperLib.ProbabilityTheory.tendstoInDistribution_forwardSeqIter_of_ae_tendsto_backwardSeqIter`):
   when the backward iterates converge almost surely to a random point `θ*`, the laws of the
   forward iterates converge weakly (and in distribution) to `μ_{θ*} = Law(θ*)`.
3. **Markov transition kernel and stationarity** (`PaperLib.ProbabilityTheory.forwardStepKernel`,
   `PaperLib.ProbabilityTheory.forwardStepProb`,
   `PaperLib.ProbabilityTheory.invariant_forwardStepKernel_of_ae_tendsto_backwardSeqIter`):
   when each operator `act f : Ω → Ω` is continuous, the forward Markov pushforward operator is
   weakly continuous on `ProbabilityMeasure Ω`, and the limiting law `μ_{θ*}` is stationary
   (`ProbabilityTheory.Kernel.Invariant`) for the forward Markov kernel.
4. **Compact-open `ContinuousMap` specializations**
   (`PaperLib.ProbabilityTheory.continuousMap_identDistrib_forwardSeqIter_backwardSeqIter`,
   `PaperLib.ProbabilityTheory.continuousMap_tendsto_law_forwardSeqIter`,
   `PaperLib.ProbabilityTheory.continuousMap_invariant_forwardStepKernel`): direct statements for
   random elements of `C(Ω, Ω)` on locally compact second-countable metric spaces `Ω` (such as
   `ℝ^d`).

## Main definitions

- `PaperLib.ProbabilityTheory.evalFinSeq`: right-to-left fold of a finite operator tuple onto `θ₀`.
- `PaperLib.ProbabilityTheory.forwardStepKernel`, `PaperLib.ProbabilityTheory.forwardStepProb`:
  one-step forward Markov transition kernel and its pushforward on `ProbabilityMeasure Ω`.

## Main results

- `PaperLib.ProbabilityTheory.evalFinSeq_zero`, `PaperLib.ProbabilityTheory.evalFinSeq_succ`,
  `PaperLib.ProbabilityTheory.evalFinSeq_backwardSeqIter`,
  `PaperLib.ProbabilityTheory.evalFinSeq_forwardSeqIter`,
  `PaperLib.ProbabilityTheory.measurable_evalFinSeq`.
- `PaperLib.ProbabilityTheory.identDistrib_forwardSeqIter_backwardSeqIter`,
  `PaperLib.ProbabilityTheory.map_forwardSeqIter_eq_map_backwardSeqIter`.
- `PaperLib.ProbabilityTheory.tendsto_law_forwardSeqIter_of_ae_tendsto_backwardSeqIter`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_forwardSeqIter_of_ae_tendsto_backwardSeqIter`.
- `PaperLib.ProbabilityTheory.isMarkovKernel_forwardStepKernel`,
  `PaperLib.ProbabilityTheory.bind_forwardStepKernel_eq_map_prod`,
  `PaperLib.ProbabilityTheory.continuous_forwardStepProb`,
  `PaperLib.ProbabilityTheory.invariant_forwardStepKernel_of_ae_tendsto_backwardSeqIter`.
- `PaperLib.ProbabilityTheory.continuousMap_identDistrib_forwardSeqIter_backwardSeqIter`,
  `PaperLib.ProbabilityTheory.continuousMap_tendsto_law_forwardSeqIter`,
  `PaperLib.ProbabilityTheory.continuousMap_invariant_forwardStepKernel`.

## References

* P. Diaconis and D. Freedman, *Iterated random functions*, SIAM Review **41** (1999), no. 1,
  45–76, doi:10.1137/S0036144598338446.
* G. Letac, *A contraction principle for certain Markov chains and its applications*, in
  *Random Matrices and Their Applications*, Contemp. Math. **50**, Amer. Math. Soc., 1986,
  263–273, doi:10.1090/conm/050/841098.
* V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer-Verlag, Berlin, 2007.
* P. Walters, *An Introduction to Ergodic Theory*, Springer-Verlag, New York, 1982,
  doi:10.1007/978-1-4612-5775-2.
-/

public section

open BoundedContinuousFunction Filter Function MeasureTheory PaperLib.Dynamics ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section FiniteFold

variable {F Ω : Type*}

/-- Fold a finite tuple `f : Fin n → F` from right to left onto `θ₀ : Ω` via `act : F → Ω → Ω`. -/
def evalFinSeq (act : F → Ω → Ω) (θ₀ : Ω) : (n : ℕ) → (Fin n → F) → Ω
  | 0, _ => θ₀
  | n + 1, f => act (f 0) (evalFinSeq act θ₀ n (fun i ↦ f i.succ))

@[simp, grind =]
lemma evalFinSeq_zero (act : F → Ω → Ω) (θ₀ : Ω) (f : Fin 0 → F) :
    evalFinSeq act θ₀ 0 f = θ₀ := by rfl

@[simp, grind =]
lemma evalFinSeq_succ (act : F → Ω → Ω) (θ₀ : Ω) (n : ℕ) (f : Fin (n + 1) → F) :
    evalFinSeq act θ₀ (n + 1) f = act (f 0) (evalFinSeq act θ₀ n (fun i ↦ f i.succ)) := by rfl

/-- Evaluating `evalFinSeq` along `(T 0, …, T (n - 1))` reproduces `backwardSeqIter`. -/
theorem evalFinSeq_backwardSeqIter (act : F → Ω → Ω) (θ₀ : Ω) (T : ℕ → F) (n : ℕ) :
    evalFinSeq act θ₀ n (fun i : Fin n ↦ T i.val) =
      backwardSeqIter (fun k ↦ act (T k)) n θ₀ := by
  induction n generalizing T with
  | zero => rw [evalFinSeq_zero, backwardSeqIter_zero]
  | succ n ih =>
    rw [evalFinSeq_succ, backwardSeqIter_succ_left]
    exact congrArg (act (T 0)) (ih (fun k ↦ T (k + 1)))

/-- Evaluating `evalFinSeq` along the reversed tuple `(T (n - 1), …, T 0)` reproduces
`forwardSeqIter`. -/
theorem evalFinSeq_forwardSeqIter (act : F → Ω → Ω) (θ₀ : Ω) (T : ℕ → F) (n : ℕ) :
    evalFinSeq act θ₀ n (fun i : Fin n ↦ T (Fin.rev i).val) =
      forwardSeqIter (fun k ↦ act (T k)) n θ₀ := by
  induction n with
  | zero => rw [evalFinSeq_zero, forwardSeqIter_zero]
  | succ n ih =>
    rw [evalFinSeq_succ, forwardSeqIter_succ]
    simp only [Fin.rev_zero, Fin.val_last, Fin.rev_succ, Fin.val_castSucc]
    exact congrArg (act (T n)) ih

/-- Measurability of `evalFinSeq` when `Function.uncurry act : F × Ω → Ω` is measurable. -/
theorem measurable_evalFinSeq [MeasurableSpace F] [MeasurableSpace Ω]
    {act : F → Ω → Ω} (hact : Measurable (Function.uncurry act)) (θ₀ : Ω) (n : ℕ) :
    Measurable (evalFinSeq act θ₀ n) := by
  induction n with
  | zero =>
    simp only [evalFinSeq]
    exact measurable_const
  | succ n ih =>
    simp only [evalFinSeq]
    have htail : Measurable (fun (f : Fin (n + 1) → F) (i : Fin n) ↦ f i.succ) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.succ
    exact hact.comp ((measurable_pi_apply 0).prodMk (ih.comp htail))

end FiniteFold

section DistributionalDuality

variable {F Ω 𝒳 : Type*} [MeasurableSpace F] [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- **Equal distribution of forward and backward iterates**: for any sequence of independent and
identically distributed random operators `T : ℕ → 𝒳 → F` acting measurably on `Ω`, the `n`-th
forward iterate `T_{n-1} ∘ ⋯ ∘ T_0 (θ₀)` and `n`-th backward iterate `T_0 ∘ ⋯ ∘ T_{n-1} (θ₀)`
are identically distributed for every `n : ℕ` and `θ₀ : Ω`. -/
theorem identDistrib_forwardSeqIter_backwardSeqIter {P : Measure 𝒳}
    (act : F → Ω → Ω) (hact : Measurable (Function.uncurry act))
    (T : ℕ → 𝒳 → F) (hmeas : ∀ i, Measurable (T i)) (hindep : iIndepFun T P)
    (hident : ∀ i, IdentDistrib (T i) (T 0) P P) (θ₀ : Ω) (n : ℕ) :
    IdentDistrib
      (fun ω ↦ forwardSeqIter (fun k ↦ act (T k ω)) n θ₀)
      (fun ω ↦ backwardSeqIter (fun k ↦ act (T k ω)) n θ₀) P P := by
  have hpi_fwd : P.map (fun ω (i : Fin n) ↦ T (Fin.rev i).val ω) =
      Measure.pi (fun _ : Fin n ↦ P.map (T 0)) := by
    have hinj : Function.Injective (fun i : Fin n ↦ (Fin.rev i).val) :=
      Fin.val_injective.comp Fin.rev_injective
    have hind : iIndepFun (fun (i : Fin n) ω ↦ T (Fin.rev i).val ω) P :=
      hindep.precomp hinj
    rw [hind.map_fun_eq_pi_map (fun i ↦ (hmeas _).aemeasurable)]
    congr 1
    ext1 i
    exact (hident (Fin.rev i).val).map_eq
  have hpi_bwd : P.map (fun ω (i : Fin n) ↦ T i.val ω) =
      Measure.pi (fun _ : Fin n ↦ P.map (T 0)) := by
    have hind : iIndepFun (fun (i : Fin n) ω ↦ T i.val ω) P :=
      hindep.precomp Fin.val_injective
    rw [hind.map_fun_eq_pi_map (fun i ↦ (hmeas _).aemeasurable)]
    congr 1
    ext1 i
    exact (hident i.val).map_eq
  have heval_meas : Measurable (evalFinSeq act θ₀ n) := measurable_evalFinSeq hact θ₀ n
  have hmeas_fwd : Measurable (fun ω ↦ forwardSeqIter (fun k ↦ act (T k ω)) n θ₀) := by
    have hcomp : (fun ω ↦ forwardSeqIter (fun k ↦ act (T k ω)) n θ₀) =
        evalFinSeq act θ₀ n ∘ (fun ω (i : Fin n) ↦ T (Fin.rev i).val ω) := by
      ext ω
      exact (evalFinSeq_forwardSeqIter act θ₀ (fun k ↦ T k ω) n).symm
    rw [hcomp]
    exact heval_meas.comp (measurable_pi_iff.2 fun i ↦ hmeas _)
  have hmeas_bwd : Measurable (fun ω ↦ backwardSeqIter (fun k ↦ act (T k ω)) n θ₀) := by
    have hcomp : (fun ω ↦ backwardSeqIter (fun k ↦ act (T k ω)) n θ₀) =
        evalFinSeq act θ₀ n ∘ (fun ω (i : Fin n) ↦ T i.val ω) := by
      ext ω
      exact (evalFinSeq_backwardSeqIter act θ₀ (fun k ↦ T k ω) n).symm
    rw [hcomp]
    exact heval_meas.comp (measurable_pi_iff.2 fun i ↦ hmeas _)
  refine ⟨hmeas_fwd.aemeasurable, hmeas_bwd.aemeasurable, ?_⟩
  have hmap_fwd : P.map (fun ω ↦ forwardSeqIter (fun k ↦ act (T k ω)) n θ₀) =
      (P.map (fun ω (i : Fin n) ↦ T (Fin.rev i).val ω)).map (evalFinSeq act θ₀ n) := by
    rw [Measure.map_map heval_meas (measurable_pi_iff.2 fun i ↦ hmeas _)]
    congr 1
    ext ω
    exact (evalFinSeq_forwardSeqIter act θ₀ (fun k ↦ T k ω) n).symm
  have hmap_bwd : P.map (fun ω ↦ backwardSeqIter (fun k ↦ act (T k ω)) n θ₀) =
      (P.map (fun ω (i : Fin n) ↦ T i.val ω)).map (evalFinSeq act θ₀ n) := by
    rw [Measure.map_map heval_meas (measurable_pi_iff.2 fun i ↦ hmeas _)]
    congr 1
    ext ω
    exact (evalFinSeq_backwardSeqIter act θ₀ (fun k ↦ T k ω) n).symm
  rw [hmap_fwd, hmap_bwd, hpi_fwd, hpi_bwd]

/-- Equality of pushforward probability measures of forward and backward iterates. -/
theorem map_forwardSeqIter_eq_map_backwardSeqIter {P : Measure 𝒳}
    (act : F → Ω → Ω) (hact : Measurable (Function.uncurry act))
    (T : ℕ → 𝒳 → F) (hmeas : ∀ i, Measurable (T i)) (hindep : iIndepFun T P)
    (hident : ∀ i, IdentDistrib (T i) (T 0) P P) (θ₀ : Ω) (n : ℕ) :
    P.map (fun ω ↦ forwardSeqIter (fun k ↦ act (T k ω)) n θ₀) =
      P.map (fun ω ↦ backwardSeqIter (fun k ↦ act (T k ω)) n θ₀) :=
  (identDistrib_forwardSeqIter_backwardSeqIter act hact T hmeas hindep hident θ₀ n).map_eq

/-- Weak convergence of the laws of forward iterates to the law of an almost-sure backward limit
`θ*` in `MeasureTheory.ProbabilityMeasure Ω`. -/
theorem tendsto_law_forwardSeqIter_of_ae_tendsto_backwardSeqIter
    [TopologicalSpace Ω] [OpensMeasurableSpace Ω] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (act : F → Ω → Ω) (hact : Measurable (Function.uncurry act))
    (T : ℕ → 𝒳 → F) (hmeas : ∀ i, Measurable (T i)) (hindep : iIndepFun T P)
    (hident : ∀ i, IdentDistrib (T i) (T 0) P P) (θ₀ : Ω)
    {θ_star : 𝒳 → Ω} (hθ : Measurable θ_star)
    (hae : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ backwardSeqIter (fun k ↦ act (T k ω)) n θ₀) atTop (𝓝 (θ_star ω))) :
    Tendsto (fun n ↦
      (P.map (fun ω ↦ forwardSeqIter (fun k ↦ act (T k ω)) n θ₀)).toProbabilityMeasure)
      atTop (𝓝 (P.map θ_star).toProbabilityMeasure) := by
  have hmeas_bwd : ∀ n, Measurable (fun ω ↦ backwardSeqIter (fun k ↦ act (T k ω)) n θ₀) := by
    intro n
    have heq : (fun ω ↦ backwardSeqIter (fun k ↦ act (T k ω)) n θ₀) =
        evalFinSeq act θ₀ n ∘ (fun ω (i : Fin n) ↦ T i.val ω) := by
      ext ω
      exact (evalFinSeq_backwardSeqIter act θ₀ (fun k ↦ T k ω) n).symm
    rw [heq]
    exact (measurable_evalFinSeq hact θ₀ n).comp (measurable_pi_iff.2 fun i ↦ hmeas _)
  have hlaw_eq : (fun n ↦
      (P.map (fun ω ↦ forwardSeqIter (fun k ↦ act (T k ω)) n θ₀)).toProbabilityMeasure) =
      (fun n ↦
        (P.map (fun ω ↦ backwardSeqIter (fun k ↦ act (T k ω)) n θ₀)).toProbabilityMeasure) := by
    ext1 n
    exact (Measure.toProbabilityMeasure_inj _ _).2
      (map_forwardSeqIter_eq_map_backwardSeqIter act hact T hmeas hindep hident θ₀ n)
  rw [hlaw_eq, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have h_int_n : ∀ n,
      ∫ ω, f ω ∂((P.map (fun ω ↦
        backwardSeqIter (fun k ↦ act (T k ω)) n θ₀)).toProbabilityMeasure : Measure Ω) =
      ∫ ω, f (backwardSeqIter (fun k ↦ act (T k ω)) n θ₀) ∂P :=
    fun n ↦ integral_map (hmeas_bwd n).aemeasurable f.continuous.aestronglyMeasurable
  have h_int_lim :
      ∫ ω, f ω ∂((P.map θ_star).toProbabilityMeasure : Measure Ω) =
      ∫ ω, f (θ_star ω) ∂P :=
    integral_map hθ.aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [h_int_n, h_int_lim]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ f.continuous.aestronglyMeasurable.comp_measurable (hmeas_bwd n))
    (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ f.norm_coe_le_norm _) ?_
  filter_upwards [hae] with ω hω
  exact f.continuous.continuousAt.tendsto.comp hω

/-- Convergence in distribution (`MeasureTheory.TendstoInDistribution`) of forward iterates to the
almost-sure backward limit `θ*`. -/
theorem tendstoInDistribution_forwardSeqIter_of_ae_tendsto_backwardSeqIter
    [TopologicalSpace Ω] [OpensMeasurableSpace Ω] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (act : F → Ω → Ω) (hact : Measurable (Function.uncurry act))
    (T : ℕ → 𝒳 → F) (hmeas : ∀ i, Measurable (T i)) (hindep : iIndepFun T P)
    (hident : ∀ i, IdentDistrib (T i) (T 0) P P) (θ₀ : Ω)
    {θ_star : 𝒳 → Ω} (hθ : Measurable θ_star)
    (hae : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ backwardSeqIter (fun k ↦ act (T k ω)) n θ₀) atTop (𝓝 (θ_star ω))) :
    TendstoInDistribution (fun n ω ↦ forwardSeqIter (fun k ↦ act (T k ω)) n θ₀) atTop
      θ_star (fun _ ↦ P) P where
  forall_aemeasurable n :=
    (identDistrib_forwardSeqIter_backwardSeqIter
      act hact T hmeas hindep hident θ₀ n).aemeasurable_fst
  aemeasurable_limit := hθ.aemeasurable
  tendsto :=
    tendsto_law_forwardSeqIter_of_ae_tendsto_backwardSeqIter act hact T hmeas hindep hident θ₀
      hθ hae

end DistributionalDuality

section MarkovStationarity

variable {F Ω 𝒳 : Type*} [MeasurableSpace F] [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- One-step Markov transition kernel on `Ω` induced by a random operator law `ν` on `F` acting
via `act : F → Ω → Ω`. -/
noncomputable def forwardStepKernel (act : F → Ω → Ω) (ν : Measure F) : Kernel Ω Ω :=
  ((Kernel.const Ω ν).prod Kernel.id).map (Function.uncurry act)

/-- `forwardStepKernel act ν` is a Markov kernel whenever `ν` is a probability measure and
`Function.uncurry act` is measurable. -/
theorem isMarkovKernel_forwardStepKernel (act : F → Ω → Ω) (ν : Measure F)
    [IsProbabilityMeasure ν] (hact : Measurable (Function.uncurry act)) :
    IsMarkovKernel (forwardStepKernel act ν) := by
  rw [forwardStepKernel]
  exact Kernel.IsMarkovKernel.map _ hact

/-- Binding a finite measure `μ` against `forwardStepKernel act ν` equals pushing forward the
product measure `ν.prod μ` along `Function.uncurry act`. -/
theorem bind_forwardStepKernel_eq_map_prod (act : F → Ω → Ω) (ν : Measure F)
    [IsProbabilityMeasure ν] (hact : Measurable (Function.uncurry act))
    (μ : Measure Ω) [SFinite μ] :
    μ.bind (forwardStepKernel act ν) = (ν.prod μ).map (Function.uncurry act) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hact hs]
  have hind : ∀ θ : Ω,
      ν ((fun f : F ↦ (f, θ)) ⁻¹' (Function.uncurry act ⁻¹' s)) =
      ∫⁻ f : F, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (act f θ) ∂ν := by
    intro θ
    have hmeas_sec : Measurable (fun f : F ↦ act f θ) :=
      hact.comp (measurable_id.prodMk measurable_const)
    change ν ((fun f : F ↦ act f θ) ⁻¹' s) = _
    rw [← lintegral_indicator_one (hmeas_sec hs)]
    rfl
  have hkern : ∀ θ : Ω, forwardStepKernel act ν θ s =
      ∫⁻ f : F, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (act f θ) ∂ν := by
    intro θ
    rw [forwardStepKernel, Kernel.map_apply' _ hact _ hs, Kernel.prod_apply]
    simp only [Kernel.const_apply, Kernel.id_apply]
    rw [Measure.prod_apply_symm (hact hs),
      lintegral_dirac' _ (measurable_measure_prodMk_right (hact hs))]
    exact hind θ
  simp_rw [hkern]
  rw [Measure.prod_apply_symm (hact hs)]
  exact lintegral_congr_ae (ae_of_all _ fun θ ↦ (hind θ).symm)

/-- Pushforward of `ProbabilityMeasure Ω` under the one-step Markov transition kernel. -/
noncomputable def forwardStepProb (act : F → Ω → Ω) (ν : Measure F) [IsProbabilityMeasure ν]
    (μ : ProbabilityMeasure Ω) : ProbabilityMeasure Ω :=
  ((ν.prod (μ : Measure Ω)).map (Function.uncurry act)).toProbabilityMeasure

/-- When every operator `act f : Ω → Ω` is continuous, the one-step Markov operator
`forwardStepProb` is continuous with respect to weak convergence on `ProbabilityMeasure Ω`. -/
theorem continuous_forwardStepProb [TopologicalSpace Ω] [FirstCountableTopology Ω]
    [OpensMeasurableSpace Ω] (act : F → Ω → Ω) (ν : Measure F) [IsProbabilityMeasure ν]
    (hact : Measurable (Function.uncurry act)) (hcont : ∀ f : F, Continuous (act f)) :
    Continuous (forwardStepProb act ν) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro g
  have hcont_g : Continuous (fun θ : Ω ↦ ∫ f : F, g (act f θ) ∂ν) :=
    continuous_of_dominated
      (fun θ ↦ (g.continuous.measurable.comp
        (hact.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
      (fun θ ↦ Eventually.of_forall fun f ↦ g.norm_coe_le_norm _) (integrable_const _)
      (ae_of_all _ fun f ↦ g.continuous.comp (hcont f))
  have hnorm_le : ∀ θ : Ω, ‖∫ f : F, g (act f θ) ∂ν‖ ≤ ‖g‖ := by
    intro θ
    have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun f ↦ g (act f θ))
      (Eventually.of_forall fun f ↦ g.norm_coe_le_norm _)
    simpa using h
  have hbdd_g : ∀ θ₁ θ₂ : Ω,
      dist (∫ f : F, g (act f θ₁) ∂ν) (∫ f : F, g (act f θ₂) ∂ν) ≤ 2 * ‖g‖ := by
    intro θ₁ θ₂
    calc
      dist (∫ f : F, g (act f θ₁) ∂ν) (∫ f : F, g (act f θ₂) ∂ν)
          ≤ ‖∫ f : F, g (act f θ₁) ∂ν‖ + ‖∫ f : F, g (act f θ₂) ∂ν‖ := dist_le_norm_add_norm _ _
      _ ≤ ‖g‖ + ‖g‖ := add_le_add (hnorm_le θ₁) (hnorm_le θ₂)
      _ = 2 * ‖g‖ := (two_mul ‖g‖).symm
  let g' : Ω →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun θ ↦ ∫ f : F, g (act f θ) ∂ν, hcont_g⟩ (2 * ‖g‖) hbdd_g
  have heq : (fun μ : ProbabilityMeasure Ω ↦
      ∫ x : Ω, g x ∂(forwardStepProb act ν μ : Measure Ω)) =
      (fun μ : ProbabilityMeasure Ω ↦ ∫ θ : Ω, g' θ ∂(μ : Measure Ω)) := by
    ext1 μ
    have hint : Integrable (fun z : F × Ω ↦ g (Function.uncurry act z))
        (ν.prod (μ : Measure Ω)) :=
      Integrable.of_bound
        (g.continuous.measurable.comp hact).aestronglyMeasurable
        ‖g‖ (Eventually.of_forall fun _ ↦ g.norm_coe_le_norm _)
    have hmap : ∫ x : Ω, g x ∂(forwardStepProb act ν μ : Measure Ω) =
        ∫ z : F × Ω, g (Function.uncurry act z) ∂(ν.prod (μ : Measure Ω)) :=
      integral_map hact.aemeasurable g.continuous.aestronglyMeasurable
    rw [hmap, integral_prod_symm _ hint]
    rfl
  rw [heq]
  exact (ProbabilityMeasure.continuous_iff_forall_continuous_integral.1 continuous_id) g'

/-- **Forward–Backward Stationarity Theorem.**
Let `T : ℕ → 𝒳 → F` be a sequence of i.i.d. random continuous operators on a pseudometric space
`Ω` with Borel `σ`-algebra, and suppose the backward iterates `T_0 ∘ ⋯ ∘ T_{n-1} (θ₀)` converge
almost surely to a measurable random point `θ* : 𝒳 → Ω`. Then the limiting distribution
`μ_{θ*} = P.map θ*` is an invariant (`ProbabilityTheory.Kernel.Invariant`) probability measure
for the forward Markov transition kernel `forwardStepKernel act (P.map (T 0))`. -/
theorem invariant_forwardStepKernel_of_ae_tendsto_backwardSeqIter
    [PseudoMetricSpace Ω] [BorelSpace Ω] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (act : F → Ω → Ω) (hact : Measurable (Function.uncurry act))
    (hcont : ∀ f : F, Continuous (act f))
    (T : ℕ → 𝒳 → F) (hmeas : ∀ i, Measurable (T i)) (hindep : iIndepFun T P)
    (hident : ∀ i, IdentDistrib (T i) (T 0) P P) (θ₀ : Ω)
    {θ_star : 𝒳 → Ω} (hθ : Measurable θ_star)
    (hae : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ backwardSeqIter (fun k ↦ act (T k ω)) n θ₀) atTop (𝓝 (θ_star ω))) :
    (forwardStepKernel act (P.map (T 0))).Invariant (P.map θ_star) := by
  let Y : ℕ → 𝒳 → Ω := fun n ω ↦ forwardSeqIter (fun k ↦ act (T k ω)) n θ₀
  let ν : Measure F := P.map (T 0)
  have hY_meas : ∀ n, Measurable (Y n) := by
    intro n
    have heq : Y n = evalFinSeq act θ₀ n ∘ (fun ω (i : Fin n) ↦ T (Fin.rev i).val ω) := by
      ext ω
      exact (evalFinSeq_forwardSeqIter act θ₀ (fun k ↦ T k ω) n).symm
    rw [heq]
    exact (measurable_evalFinSeq hact θ₀ n).comp (measurable_pi_iff.2 fun i ↦ hmeas _)
  let μs : ℕ → ProbabilityMeasure Ω := fun n ↦ (P.map (Y n)).toProbabilityMeasure
  let μ_star : ProbabilityMeasure Ω := (P.map θ_star).toProbabilityMeasure
  have hstep : ∀ n, μs (n + 1) = forwardStepProb act ν (μs n) := by
    intro n
    dsimp only [μs, forwardStepProb]
    rw [Measure.toProbabilityMeasure_inj]
    have hdisj : Disjoint ({n} : Finset ℕ) (Finset.range n) :=
      Finset.disjoint_singleton_left.2 Finset.notMem_range_self
    have hind_block := hindep.indepFun_finset {n} (Finset.range n) hdisj hmeas
    let φ₁ : (({n} : Finset ℕ) → F) → F := fun g ↦ g ⟨n, Finset.mem_singleton_self n⟩
    let φ₂ : (Finset.range n → F) → Ω := fun g ↦ evalFinSeq act θ₀ n
      (fun i : Fin n ↦ g ⟨(Fin.rev i).val, Finset.mem_range.2 (Fin.rev i).isLt⟩)
    have hφ₁ : Measurable φ₁ := measurable_pi_apply _
    have hφ₂ : Measurable φ₂ :=
      (measurable_evalFinSeq hact θ₀ n).comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply _)
    have hind_TY : IndepFun (T n) (Y n) P := by
      have h1 : (fun ω ↦ φ₁ (fun i : ({n} : Finset ℕ) ↦ T i.val ω)) = T n := rfl
      have h2 : (fun ω ↦ φ₂ (fun i : Finset.range n ↦ T i.val ω)) = Y n := by
        ext ω
        exact evalFinSeq_forwardSeqIter act θ₀ (fun k ↦ T k ω) n
      rw [← h1, ← h2]
      exact hind_block.comp hφ₁ hφ₂
    have hprod_map : P.map (fun ω ↦ (T n ω, Y n ω)) = ν.prod (P.map (Y n)) := by
      rw [hind_TY.map_prod_eq_prod_map_map (hmeas n).aemeasurable (hY_meas n).aemeasurable,
        (hident n).map_eq]
    have hY_succ_eq : Y (n + 1) = Function.uncurry act ∘ (fun ω ↦ (T n ω, Y n ω)) := by
      ext ω
      simp [Y, forwardSeqIter_succ]
    rw [hY_succ_eq, ← Measure.map_map hact ((hmeas n).prodMk (hY_meas n)), hprod_map]
    rfl
  have htend : Tendsto μs atTop (𝓝 μ_star) :=
    tendsto_law_forwardSeqIter_of_ae_tendsto_backwardSeqIter act hact T hmeas hindep hident θ₀
      hθ hae
  have htend_succ : Tendsto (fun n ↦ μs (n + 1)) atTop (𝓝 μ_star) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have htend_step : Tendsto (fun n ↦ forwardStepProb act ν (μs n)) atTop
      (𝓝 (forwardStepProb act ν μ_star)) :=
    (continuous_forwardStepProb act ν hact hcont).continuousAt.tendsto.comp htend
  have heq_prob : forwardStepProb act ν μ_star = μ_star :=
    tendsto_nhds_unique (htend_step.congr (fun n ↦ (hstep n).symm)) htend_succ
  rw [Kernel.Invariant, bind_forwardStepKernel_eq_map_prod _ _ hact]
  exact congrArg Subtype.val heq_prob

end MarkovStationarity

section ContinuousMapSpecializations

variable {Ω 𝒳 : Type*} [MetricSpace Ω] [LocallyCompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [MeasurableSpace 𝒳]

private lemma measurable_continuousMap_eval :
    Measurable (Function.uncurry (fun (f : C(Ω, Ω)) (x : Ω) ↦ f x)) :=
  continuous_eval.measurable

/-- Equal distribution of forward and backward iterates for i.i.d. random continuous maps
`T : ℕ → 𝒳 → C(Ω, Ω)`. -/
theorem continuousMap_identDistrib_forwardSeqIter_backwardSeqIter
    {P : Measure 𝒳} (T : ℕ → 𝒳 → C(Ω, Ω)) (hmeas : ∀ i, Measurable (T i))
    (hindep : iIndepFun T P) (hident : ∀ i, IdentDistrib (T i) (T 0) P P)
    (θ₀ : Ω) (n : ℕ) :
    IdentDistrib
      (fun ω ↦ forwardSeqIter (fun k x ↦ T k ω x) n θ₀)
      (fun ω ↦ backwardSeqIter (fun k x ↦ T k ω x) n θ₀) P P :=
  identDistrib_forwardSeqIter_backwardSeqIter (fun (f : C(Ω, Ω)) x ↦ f x)
    measurable_continuousMap_eval T hmeas hindep hident θ₀ n

/-- Convergence in distribution of forward iterates to the law of the almost-sure backward limit
for i.i.d. random continuous maps `T : ℕ → 𝒳 → C(Ω, Ω)`. -/
theorem continuousMap_tendsto_law_forwardSeqIter
    {P : Measure 𝒳} [IsProbabilityMeasure P] (T : ℕ → 𝒳 → C(Ω, Ω))
    (hmeas : ∀ i, Measurable (T i)) (hindep : iIndepFun T P)
    (hident : ∀ i, IdentDistrib (T i) (T 0) P P) (θ₀ : Ω)
    {θ_star : 𝒳 → Ω} (hθ : Measurable θ_star)
    (hae : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ backwardSeqIter (fun k x ↦ T k ω x) n θ₀) atTop (𝓝 (θ_star ω))) :
    Tendsto (fun n ↦
      (P.map (fun ω ↦ forwardSeqIter (fun k x ↦ T k ω x) n θ₀)).toProbabilityMeasure)
      atTop (𝓝 (P.map θ_star).toProbabilityMeasure) :=
  tendsto_law_forwardSeqIter_of_ae_tendsto_backwardSeqIter (fun (f : C(Ω, Ω)) x ↦ f x)
    measurable_continuousMap_eval T hmeas hindep hident θ₀ hθ hae

/-- Stationarity of the limiting law `P.map θ_star` under the forward Markov transition kernel
for i.i.d. random continuous maps `T : ℕ → 𝒳 → C(Ω, Ω)`. -/
theorem continuousMap_invariant_forwardStepKernel
    {P : Measure 𝒳} [IsProbabilityMeasure P] (T : ℕ → 𝒳 → C(Ω, Ω))
    (hmeas : ∀ i, Measurable (T i)) (hindep : iIndepFun T P)
    (hident : ∀ i, IdentDistrib (T i) (T 0) P P) (θ₀ : Ω)
    {θ_star : 𝒳 → Ω} (hθ : Measurable θ_star)
    (hae : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ backwardSeqIter (fun k x ↦ T k ω x) n θ₀) atTop (𝓝 (θ_star ω))) :
    (forwardStepKernel (fun (f : C(Ω, Ω)) x ↦ f x) (P.map (T 0))).Invariant (P.map θ_star) :=
  invariant_forwardStepKernel_of_ae_tendsto_backwardSeqIter (fun (f : C(Ω, Ω)) x ↦ f x)
    measurable_continuousMap_eval (fun f ↦ f.continuous) T hmeas hindep hident θ₀ hθ hae

end ContinuousMapSpecializations

end PaperLib.ProbabilityTheory
