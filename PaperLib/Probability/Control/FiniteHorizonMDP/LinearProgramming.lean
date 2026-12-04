module

public import PaperLib.Probability.Control.FiniteHorizonMDP.Bellman

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Bellman Subharmonic Linear Programs, Radon–Nikodym Recovery, and Lexicographic Selection

Infinite-dimensional linear programming theory for finite-horizon controlled Markov decision
processes (MDPs) over general measurable state spaces and compact Polish action spaces:

1. **Bellman subharmonic tuples and unweighted LP attainment**: `IsBellmanSubharmonic`,
   pointwise upper bound `J k x ≤ bellmanValue M k x`, and attainment by `bellmanValue M`.
2. **Parametric unweighted Bellman LP**: `parametricMDP` and `IsParametricBellmanSubharmonic`
   for affine cost perturbations $(\ell_k + \lambda c_k, g + \lambda c_N)$ ($\lambda \ge 0$),
   characterizing global parametric LP optimizers via maximizing $\lambda \mapsto J_0^\lambda(x_0)$
   over $\lambda \ge 0$.
3. **Weighted Bellman LP recovery**: `weightedBellmanObjective`, `IsWeightedBellmanLPOptimal`,
   `fullWeightedBellmanObjective`, and `IsFullWeightedBellmanLPOptimal` for a finite nonnegative
   weighting measure $\nu$: attainment by `bellmanValue M`, $J_0(x_0) = J_0^\star(x_0)$,
   $\nu$-a.e. agreement $J_k = J_k^\star$ ($k \ge 1$), and everywhere equality under continuity
   when $\nu$ is positive on nonempty open sets.
4. **Radon–Nikodym transition densities and null-set integral invariance**: null-set integral
   invariance under $\mu \ll \nu$ and existence and $\nu$-a.e. uniqueness of nonnegative measurable
   transition densities for $\sigma$-finite dominating measures $\nu$.
5. **Greedy action invariance and lexicographic secondary optimization**: under
   $T(\cdot \mid x, u) \ll \nu$, every $\nu$-weighted LP optimizer $J_{0:N}$ induces
   $Q_k^J = Q_k^\star$, so every $J$-greedy Markov policy is globally optimal over Markov, mixed,
   and causal policies, and `lpLexMinPolicy` / `lpLexMaxPolicy` optimize secondary cumulative and
   terminal expected costs over all $J$-greedy policies.

## Main declarations

- Subharmonic & parametric LP: `ProbabilityTheory.IsBellmanSubharmonic`,
  `ProbabilityTheory.isBellmanSubharmonic_iff`,
  `ProbabilityTheory.IsBellmanSubharmonic.le_bellmanValue`,
  `ProbabilityTheory.bellmanValue_isBellmanSubharmonic`,
  `ProbabilityTheory.isGreatest_bellmanSubharmonic_eval`, `ProbabilityTheory.parametricMDP`,
  `ProbabilityTheory.IsParametricBellmanSubharmonic`,
  `ProbabilityTheory.isRegularMDP_parametricMDP`, `ProbabilityTheory.parametricBellmanValue`,
  `ProbabilityTheory.isMaxOn_parametricBellmanLP_iff`,
  `ProbabilityTheory.isGreatest_parametricBellmanLP_of_isMaxOn`.
- Weighted LP & Radon–Nikodym: `ProbabilityTheory.weightedBellmanObjective`,
  `ProbabilityTheory.fullWeightedBellmanObjective`, `ProbabilityTheory.IsWeightedBellmanLPOptimal`,
  `ProbabilityTheory.IsFullWeightedBellmanLPOptimal`,
  `ProbabilityTheory.bellmanValue_isWeightedBellmanLPOptimal`,
  `ProbabilityTheory.bellmanValue_isFullWeightedBellmanLPOptimal`,
  `ProbabilityTheory.IsWeightedBellmanLPOptimal.eval_zero_eq`,
  `ProbabilityTheory.IsWeightedBellmanLPOptimal.ae_eq_bellmanValue`,
  `ProbabilityTheory.IsWeightedBellmanLPOptimal.eq_of_continuous`,
  `ProbabilityTheory.IsFullWeightedBellmanLPOptimal.ae_eq_bellmanValue`,
  `ProbabilityTheory.IsFullWeightedBellmanLPOptimal.isWeightedBellmanLPOptimal`,
  `ProbabilityTheory.integral_eq_of_ae_eq_of_absCont`,
  `ProbabilityTheory.exists_radonNikodymDensity_kernel`,
  `ProbabilityTheory.exists_radonNikodymDensity_kernel_family`.
- Greedy & lexicographic synthesis: `ProbabilityTheory.bellmanQ_eq_of_isWeightedBellmanLPOptimal`,
  `ProbabilityTheory.isGreedyPolicy_iff_of_isWeightedBellmanLPOptimal`,
  `ProbabilityTheory.exists_isGreedyPolicy_of_isWeightedBellmanLPOptimal`,
  `ProbabilityTheory.expectedTrajCost_eq_bellmanValue_of_isWeightedBellmanLPOptimal`,
  `ProbabilityTheory.expectedTrajCost_le_of_isWeightedBellmanLPOptimal`,
  `ProbabilityTheory.expectedTrajCost_le_mixed_of_isWeightedBellmanLPOptimal`,
  `ProbabilityTheory.expectedTrajCost_le_causal_of_isWeightedBellmanLPOptimal`,
  `ProbabilityTheory.lpLexMinVal`, `ProbabilityTheory.lpLexMinQ`, `ProbabilityTheory.lpLexMaxVal`,
  `ProbabilityTheory.lpLexMinPolicy`, `ProbabilityTheory.lpLexMaxPolicy`,
  `ProbabilityTheory.isGreedyPolicy_lpLexMinPolicy`,
  `ProbabilityTheory.expectedTrajCost_lpLexMinPolicy_le`,
  `ProbabilityTheory.expectedTrajTerminal_lpLexMinPolicy_le`,
  `ProbabilityTheory.isGreedyPolicy_lpLexMaxPolicy`,
  `ProbabilityTheory.le_expectedTrajCost_lpLexMaxPolicy`,
  `ProbabilityTheory.le_expectedTrajTerminal_lpLexMaxPolicy`.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace ProbabilityTheory

section SubharmonicLP

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- A tuple $J_{0:N}$ of measurable, kernel-integrable value functions is **Bellman subharmonic**
for $\mathcal{M}$ if $J_N \le g$ and $J_k(x) \le \ell_k(x, u) + \int J_{k+1}(y)\,T(dy \mid x, u)$
for all $k, x, u$. -/
structure IsBellmanSubharmonic {N : ℕ} (M : KernelMDP X U N)
    (J : Fin (N + 1) → X → ℝ) : Prop where
  measurable : ∀ k : Fin (N + 1), Measurable (J k)
  integrable : ∀ (k : Fin (N + 1)) (x : X) (u : U), Integrable (J k) (M.kernel (x, u))
  terminal_le : ∀ x : X, J (Fin.last N) x ≤ M.terminalCost x
  step_le : ∀ (k : Fin N) (x : X) (u : U),
    J k.castSucc x ≤ M.stageCost k x u + ∫ y, J k.succ y ∂(M.kernel (x, u))

lemma isBellmanSubharmonic_iff {N : ℕ} (M : KernelMDP X U N)
    (J : Fin (N + 1) → X → ℝ) : IsBellmanSubharmonic M J ↔
      (∀ k, Measurable (J k)) ∧ (∀ k x u, Integrable (J k) (M.kernel (x, u))) ∧
      (∀ x, J (Fin.last N) x ≤ M.terminalCost x) ∧ (∀ (k : Fin N) x u,
        J k.castSucc x ≤ M.stageCost k x u + ∫ y, J k.succ y ∂(M.kernel (x, u))) :=
  ⟨fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩⟩

lemma IsBellmanSubharmonic.tail {N : ℕ} {M : KernelMDP X U (N + 1)}
    {J : Fin (N + 2) → X → ℝ} (hJ : IsBellmanSubharmonic M J) :
    IsBellmanSubharmonic M.tail (fun k ↦ J k.succ) :=
  ⟨fun k ↦ hJ.measurable k.succ, fun k ↦ hJ.integrable k.succ, hJ.terminal_le,
    fun k ↦ hJ.step_le k.succ⟩

/-- General backward `sInf` upper bound for Bellman subharmonic tuples. -/
theorem IsBellmanSubharmonic.le_of_bellmanEq [Nonempty U] :
    ∀ {N : ℕ} {M : KernelMDP X U N} {J V : Fin (N + 1) → X → ℝ},
      IsBellmanSubharmonic M J →
      (∀ (k : Fin (N + 1)) (x : X) (u : U), Integrable (V k) (M.kernel (x, u))) →
      (∀ x : X, M.terminalCost x ≤ V (Fin.last N) x) → (∀ (k : Fin N) (x : X), sInf
        (Set.range fun u : U ↦ M.stageCost k x u + ∫ y, V k.succ y ∂(M.kernel (x, u))) ≤
        V k.castSucc x) → ∀ (k : Fin (N + 1)) (x : X), J k x ≤ V k x
  | 0, _, _, _, hJ, _, hV_last, _, k, x =>
      Fin.eq_zero k ▸ (hJ.terminal_le x).trans (hV_last x)
  | n + 1, M, J, V, hJ, hV_int, hV_last, hV_step, k, x => by
      have h_ih := IsBellmanSubharmonic.le_of_bellmanEq hJ.tail
        (fun j ↦ hV_int j.succ) hV_last (fun j ↦ hV_step j.succ)
      cases k using Fin.cases with
      | zero =>
          refine (le_csInf (Set.range_nonempty _) ?_).trans (hV_step 0 x)
          rintro _ ⟨u, rfl⟩
          exact (hJ.step_le 0 x u).trans (add_le_add le_rfl (integral_mono
            (hJ.integrable (0 : Fin (n + 1)).succ x u)
            (hV_int (0 : Fin (n + 1)).succ x u) (h_ih 0)))
      | succ j => exact h_ih j x

/-- Pointwise upper bound `J k x ≤ bellmanValue M k x` assuming measurability and boundedness. -/
theorem IsBellmanSubharmonic.le_bellmanValue_of_bounded [TopologicalSpace U] [Nonempty U]
    {N : ℕ} {M : KernelMDP X U N} [IsRegularMDP M] {J : Fin (N + 1) → X → ℝ}
    (hJ : IsBellmanSubharmonic M J) (hV_meas : ∀ k, Measurable (bellmanValue M k))
    (hV_bdd : ∃ C : ℝ, ∀ k x, |bellmanValue M k x| ≤ C) (k : Fin (N + 1)) (x : X) :
    J k x ≤ bellmanValue M k x :=
  let ⟨C, hC⟩ := hV_bdd
  hJ.le_of_bellmanEq (fun j _ _ ↦ integrable_of_bounded_measurable _ (hV_meas j) ⟨C, hC j⟩)
    (fun x' ↦ le_of_eq (bellmanValue_last M x').symm) (fun j x' ↦ by
      rw [show (fun u : U ↦ M.stageCost j x' u + ∫ y, bellmanValue M j.succ y ∂(M.kernel (x', u))) =
        bellmanQ M j x' from funext fun u ↦ (bellmanQ_def M j x' u).symm,
        ← bellmanValue_castSucc M j x']) k x

/-- Every Bellman subharmonic tuple is bounded above pointwise by `bellmanValue M`. -/
theorem IsBellmanSubharmonic.le_bellmanValue [TopologicalSpace U] [PolishSpace U]
    [CompactSpace U] [Nonempty U] [BorelSpace U] {N : ℕ} {M : KernelMDP X U N}
    [IsRegularMDP M] {J : Fin (N + 1) → X → ℝ} (hJ : IsBellmanSubharmonic M J)
    (k : Fin (N + 1)) (x : X) : J k x ≤ bellmanValue M k x :=
  hJ.le_bellmanValue_of_bounded (measurable_bellmanValue M) (bounded_bellmanValue M) k x

/-- The Bellman optimality value tuple `bellmanValue M` is Bellman subharmonic. -/
theorem bellmanValue_isBellmanSubharmonic [TopologicalSpace U] [PolishSpace U]
    [CompactSpace U] [Nonempty U] [BorelSpace U] {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] : IsBellmanSubharmonic M (bellmanValue M) where
  measurable := measurable_bellmanValue M
  integrable k _ _ := (bounded_bellmanValue M).elim fun C hC ↦
    integrable_of_bounded_measurable _ (measurable_bellmanValue M k) ⟨C, hC k⟩
  terminal_le x := le_of_eq (bellmanValue_last M x)
  step_le k x u := by rw [← bellmanQ_def M k x u]; exact bellmanValue_le_bellmanQ M k x u

/-- `bellmanValue M k x₀` is the greatest value of `J k x₀` over Bellman subharmonic tuples. -/
theorem isGreatest_bellmanSubharmonic_eval [TopologicalSpace U] [PolishSpace U]
    [CompactSpace U] [Nonempty U] [BorelSpace U] {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] (k : Fin (N + 1)) (x₀ : X) :
    IsGreatest {v : ℝ | ∃ J, IsBellmanSubharmonic M J ∧ J k x₀ = v} (bellmanValue M k x₀) :=
  ⟨⟨bellmanValue M, bellmanValue_isBellmanSubharmonic M, rfl⟩,
   by rintro _ ⟨J, hJ, rfl⟩; exact hJ.le_bellmanValue k x₀⟩

end SubharmonicLP

section ParametricLP

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

section ParametricDefs

variable {N : ℕ} (M : KernelMDP X U N) (cStage : Fin N → X → U → ℝ)
  (hcStage_meas : ∀ k u, Measurable fun x ↦ cStage k x u) (cTerm : X → ℝ)
  (hcTerm_meas : Measurable cTerm)

/-- Parametric MDP $\mathcal{M}(\lambda)$ with stage costs $\ell_k + \lambda c_k$ and terminal
cost $g + \lambda c_N$. -/
@[expose] def parametricMDP (lam : ℝ) : KernelMDP X U N := M.withCosts
  (fun k x u ↦ M.stageCost k x u + lam * cStage k x u) (fun x ↦ M.terminalCost x + lam * cTerm x)
  (fun k u ↦ (M.measurable_stageCost k u).add ((hcStage_meas k u).const_mul lam))
  (M.measurable_terminalCost.add (hcTerm_meas.const_mul lam))

@[simp] lemma parametricMDP_kernel (lam : ℝ) :
    (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam).kernel = M.kernel := rfl

@[simp] lemma parametricMDP_stageCost (lam : ℝ) (k : Fin N) (x : X) (u : U) :
    (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam).stageCost k x u =
      M.stageCost k x u + lam * cStage k x u := rfl

@[simp] lemma parametricMDP_terminalCost (lam : ℝ) (x : X) :
    (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam).terminalCost x =
      M.terminalCost x + lam * cTerm x := rfl

/-- Feasibility predicate for the parametric unweighted Bellman LP. -/
@[expose] def IsParametricBellmanSubharmonic (p : ℝ × (Fin (N + 1) → X → ℝ)) : Prop :=
  0 ≤ p.1 ∧ IsBellmanSubharmonic (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas p.1) p.2

@[simp] lemma isParametricBellmanSubharmonic_iff (lam : ℝ) (J : Fin (N + 1) → X → ℝ) :
    IsParametricBellmanSubharmonic M cStage hcStage_meas cTerm hcTerm_meas (lam, J) ↔ 0 ≤ lam ∧
      IsBellmanSubharmonic (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam) J := Iff.rfl

end ParametricDefs

section ParametricRegular

variable [TopologicalSpace U] {N : ℕ} (M : KernelMDP X U N) [hM : IsRegularMDP M]
  (cStage : Fin N → X → U → ℝ) (hcStage_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
  (hcStage_cont : ∀ k x, Continuous (cStage k x))
  (hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C)
  (cTerm : X → ℝ) (hcTerm_meas : Measurable cTerm) (hcTerm_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
include hcStage_cont hcStage_bdd hcTerm_bdd

/-- Regularity of `parametricMDP` under bounded Carathéodory perturbations. -/
lemma isRegularMDP_parametricMDP (lam : ℝ) :
    IsRegularMDP (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam) :=
  IsRegularMDP.withCosts M _ _ _ _
    (fun k x ↦ (hM.stageCost_continuous k x).add (continuous_const.mul (hcStage_cont k x)))
    (fun k ↦ let ⟨C₁, h₁⟩ := hM.stageCost_bounded k; let ⟨C₂, h₂⟩ := hcStage_bdd k
      ⟨C₁ + |lam| * C₂, fun x u ↦ (abs_add_le _ _).trans (add_le_add (h₁ x u)
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h₂ x u) (abs_nonneg lam)))⟩)
    (let ⟨C₁, h₁⟩ := hM.terminalCost_bounded; let ⟨C₂, h₂⟩ := hcTerm_bdd
      ⟨C₁ + |lam| * C₂, fun x ↦ (abs_add_le _ _).trans (add_le_add (h₁ x)
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h₂ x) (abs_nonneg lam)))⟩)

/-- Bellman optimality value functions $J_{0:N}^\lambda$ for `parametricMDP`. -/
@[expose] noncomputable def parametricBellmanValue (lam : ℝ) : Fin (N + 1) → X → ℝ :=
  @bellmanValue X U _ _ _ N (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam)
    (isRegularMDP_parametricMDP M cStage hcStage_meas hcStage_cont hcStage_bdd
      cTerm hcTerm_meas hcTerm_bdd lam)

lemma bellmanValue_parametricMDP_eq (lam : ℝ)
    [hReg : IsRegularMDP (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam)] :
    bellmanValue (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam) =
      parametricBellmanValue M cStage hcStage_meas hcStage_cont hcStage_bdd
        cTerm hcTerm_meas hcTerm_bdd lam := by
  cases Subsingleton.elim hReg (isRegularMDP_parametricMDP M cStage hcStage_meas hcStage_cont
    hcStage_bdd cTerm hcTerm_meas hcTerm_bdd lam); rfl

/-- Equivalence between global optimality in the parametric unweighted Bellman LP and maximizing
$\lambda \mapsto J_0^\lambda(x_0)$ over $\lambda \in [0, \infty)$. -/
theorem isMaxOn_parametricBellmanLP_iff [PolishSpace U] [CompactSpace U] [Nonempty U]
    [BorelSpace U] (x₀ : X) (lamStar : ℝ) :
    0 ≤ lamStar ∧ IsMaxOn (fun p : ℝ × (Fin (N + 1) → X → ℝ) ↦ p.2 0 x₀)
        {p | IsParametricBellmanSubharmonic M cStage hcStage_meas cTerm hcTerm_meas p}
        (lamStar, parametricBellmanValue M cStage hcStage_meas hcStage_cont hcStage_bdd
          cTerm hcTerm_meas hcTerm_bdd lamStar) ↔
      0 ≤ lamStar ∧ IsMaxOn (fun lam ↦ parametricBellmanValue M cStage hcStage_meas hcStage_cont
          hcStage_bdd cTerm hcTerm_meas hcTerm_bdd lam 0 x₀) (Set.Ici 0) lamStar := by
  refine and_congr_right fun _ ↦ ?_
  refine ⟨fun h_max lam hlam ↦ h_max (show IsParametricBellmanSubharmonic M cStage hcStage_meas
      cTerm hcTerm_meas (lam, parametricBellmanValue M cStage hcStage_meas hcStage_cont
        hcStage_bdd cTerm hcTerm_meas hcTerm_bdd lam) from ⟨Set.mem_Ici.mp hlam, by
          let _ := isRegularMDP_parametricMDP M cStage hcStage_meas hcStage_cont hcStage_bdd
            cTerm hcTerm_meas hcTerm_bdd lam
          rw [← bellmanValue_parametricMDP_eq]; exact bellmanValue_isBellmanSubharmonic _⟩),
    fun h_max ⟨lam, J⟩ ⟨hlam, hJ⟩ ↦ ?_⟩
  let _ := isRegularMDP_parametricMDP M cStage hcStage_meas hcStage_cont hcStage_bdd
    cTerm hcTerm_meas hcTerm_bdd lam
  exact (show J 0 x₀ ≤ parametricBellmanValue M cStage hcStage_meas hcStage_cont hcStage_bdd
      cTerm hcTerm_meas hcTerm_bdd lam 0 x₀ by
    rw [← bellmanValue_parametricMDP_eq]; exact hJ.le_bellmanValue 0 x₀).trans
    (h_max (Set.mem_Ici.mpr hlam))

/-- Attainment of the greatest value in the parametric unweighted Bellman LP at $\lambda^\star$. -/
theorem isGreatest_parametricBellmanLP_of_isMaxOn [PolishSpace U] [CompactSpace U] [Nonempty U]
    [BorelSpace U] (x₀ : X) {lamStar : ℝ} (hlamStar : 0 ≤ lamStar)
    (h_max : IsMaxOn (fun lam ↦ parametricBellmanValue M cStage hcStage_meas hcStage_cont
      hcStage_bdd cTerm hcTerm_meas hcTerm_bdd lam 0 x₀) (Set.Ici 0) lamStar) :
    IsGreatest {v : ℝ | ∃ lam J, IsParametricBellmanSubharmonic M cStage hcStage_meas
        cTerm hcTerm_meas (lam, J) ∧ J 0 x₀ = v}
      (parametricBellmanValue M cStage hcStage_meas hcStage_cont hcStage_bdd
        cTerm hcTerm_meas hcTerm_bdd lamStar 0 x₀) := by
  let _ := isRegularMDP_parametricMDP M cStage hcStage_meas hcStage_cont hcStage_bdd
    cTerm hcTerm_meas hcTerm_bdd lamStar
  refine ⟨⟨lamStar, _, ⟨hlamStar, ?_⟩, rfl⟩, fun v ⟨lam, J, h_sub, hv⟩ ↦ hv ▸
    ((isMaxOn_parametricBellmanLP_iff M cStage hcStage_meas hcStage_cont hcStage_bdd
      cTerm hcTerm_meas hcTerm_bdd x₀ lamStar).mpr ⟨hlamStar, h_max⟩).2 h_sub⟩
  rw [← bellmanValue_parametricMDP_eq]; exact bellmanValue_isBellmanSubharmonic _

end ParametricRegular

end ParametricLP

section WeightedLP

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- Objective functional $J_0(x_0) + \sum_{k=0}^{N-1} \int_X J_{k+1}(x)\,d\nu(x)$. -/
@[expose] noncomputable def weightedBellmanObjective {N : ℕ} (ν : Measure X) (x₀ : X)
    (J : Fin (N + 1) → X → ℝ) : ℝ := J 0 x₀ + ∑ k : Fin N, ∫ x, J k.succ x ∂ν

lemma weightedBellmanObjective_def {N : ℕ} (ν : Measure X) (x₀ : X)
    (J : Fin (N + 1) → X → ℝ) :
    weightedBellmanObjective ν x₀ J = J 0 x₀ + ∑ k : Fin N, ∫ x, J k.succ x ∂ν := rfl

/-- Full-sum objective functional $J_0(x_0) + \sum_{k=0}^N \int_X J_k(x)\,d\nu(x)$. -/
@[expose] noncomputable def fullWeightedBellmanObjective {N : ℕ} (ν : Measure X) (x₀ : X)
    (J : Fin (N + 1) → X → ℝ) : ℝ := J 0 x₀ + ∑ k : Fin (N + 1), ∫ x, J k x ∂ν

lemma fullWeightedBellmanObjective_def {N : ℕ} (ν : Measure X) (x₀ : X)
    (J : Fin (N + 1) → X → ℝ) :
    fullWeightedBellmanObjective ν x₀ J = J 0 x₀ + ∑ k : Fin (N + 1), ∫ x, J k x ∂ν := rfl

lemma fullWeightedBellmanObjective_eq_add {N : ℕ} (ν : Measure X) (x₀ : X)
    (J : Fin (N + 1) → X → ℝ) : fullWeightedBellmanObjective ν x₀ J =
      weightedBellmanObjective ν x₀ J + ∫ x, J 0 x ∂ν := by
  simp only [fullWeightedBellmanObjective_def, weightedBellmanObjective_def, Fin.sum_univ_succ]
  ring

/-- Optimality predicate for the $\nu$-weighted Bellman linear program starting at $x_0$. -/
structure IsWeightedBellmanLPOptimal {N : ℕ} (M : KernelMDP X U N)
    (ν : Measure X) (x₀ : X) (J : Fin (N + 1) → X → ℝ) : Prop where
  subharmonic : IsBellmanSubharmonic M J
  integrable_weight : ∀ k : Fin (N + 1), Integrable (J k) ν
  le_objective : ∀ (J' : Fin (N + 1) → X → ℝ), IsBellmanSubharmonic M J' →
    (∀ k : Fin (N + 1), Integrable (J' k) ν) →
    weightedBellmanObjective ν x₀ J' ≤ weightedBellmanObjective ν x₀ J

lemma isWeightedBellmanLPOptimal_iff {N : ℕ} (M : KernelMDP X U N)
    (ν : Measure X) (x₀ : X) (J : Fin (N + 1) → X → ℝ) :
    IsWeightedBellmanLPOptimal M ν x₀ J ↔ IsBellmanSubharmonic M J ∧
      (∀ k : Fin (N + 1), Integrable (J k) ν) ∧ (∀ (J' : Fin (N + 1) → X → ℝ),
        IsBellmanSubharmonic M J' → (∀ k : Fin (N + 1), Integrable (J' k) ν) →
        weightedBellmanObjective ν x₀ J' ≤ weightedBellmanObjective ν x₀ J) :=
  ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩⟩

/-- Optimality predicate for the full-sum $\nu$-weighted Bellman linear program. -/
structure IsFullWeightedBellmanLPOptimal {N : ℕ} (M : KernelMDP X U N)
    (ν : Measure X) (x₀ : X) (J : Fin (N + 1) → X → ℝ) : Prop where
  subharmonic : IsBellmanSubharmonic M J
  integrable_weight : ∀ k : Fin (N + 1), Integrable (J k) ν
  le_objective : ∀ (J' : Fin (N + 1) → X → ℝ), IsBellmanSubharmonic M J' →
    (∀ k : Fin (N + 1), Integrable (J' k) ν) →
    fullWeightedBellmanObjective ν x₀ J' ≤ fullWeightedBellmanObjective ν x₀ J

section RegularWeightedLP

variable [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]

private lemma integrable_bellmanValue_weight {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] (ν : Measure X) [IsFiniteMeasure ν] (k : Fin (N + 1)) :
    Integrable (bellmanValue M k) ν := (bounded_bellmanValue M).elim fun C hC ↦
  integrable_of_bounded_measurable ν (measurable_bellmanValue M k) ⟨C, hC k⟩

/-- For any finite measure $\nu$, `bellmanValue M` is optimal for the $\nu$-weighted LP. -/
theorem bellmanValue_isWeightedBellmanLPOptimal {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] (ν : Measure X) [IsFiniteMeasure ν] (x₀ : X) :
    IsWeightedBellmanLPOptimal M ν x₀ (bellmanValue M) :=
  ⟨bellmanValue_isBellmanSubharmonic M, integrable_bellmanValue_weight M ν,
    fun _ hJ' hJ'_int ↦ add_le_add (hJ'.le_bellmanValue 0 x₀) (Finset.sum_le_sum fun k _ ↦
      integral_mono (hJ'_int k.succ) (integrable_bellmanValue_weight M ν k.succ)
        (hJ'.le_bellmanValue k.succ))⟩

/-- For any finite measure $\nu$, `bellmanValue M` also maximizes `fullWeightedBellmanObjective`. -/
theorem bellmanValue_isFullWeightedBellmanLPOptimal {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] (ν : Measure X) [IsFiniteMeasure ν] (x₀ : X) :
    IsFullWeightedBellmanLPOptimal M ν x₀ (bellmanValue M) :=
  ⟨bellmanValue_isBellmanSubharmonic M, integrable_bellmanValue_weight M ν,
    fun _ hJ' hJ'_int ↦ add_le_add (hJ'.le_bellmanValue 0 x₀) (Finset.sum_le_sum fun k _ ↦
      integral_mono (hJ'_int k) (integrable_bellmanValue_weight M ν k) (hJ'.le_bellmanValue k))⟩

private lemma weighted_sum_sub_eq_zero {N : ℕ} {M : KernelMDP X U N} [IsRegularMDP M]
    {ν : Measure X} [IsFiniteMeasure ν] {x₀ : X} {J : Fin (N + 1) → X → ℝ}
    (hJ_sub : IsBellmanSubharmonic M J) (hJ_int : ∀ k, Integrable (J k) ν)
    {ι : Type*} [Fintype ι] (idx : ι → Fin (N + 1))
    (h_le : bellmanValue M 0 x₀ + ∑ i : ι, ∫ x, bellmanValue M (idx i) x ∂ν ≤
      J 0 x₀ + ∑ i : ι, ∫ x, J (idx i) x ∂ν) :
    bellmanValue M 0 x₀ - J 0 x₀ = 0 ∧
      ∑ i : ι, ∫ x, (bellmanValue M (idx i) x - J (idx i) x) ∂ν = 0 := by
  have h_nonpos : (bellmanValue M 0 x₀ - J 0 x₀) +
      ∑ i : ι, ∫ x, (bellmanValue M (idx i) x - J (idx i) x) ∂ν ≤ 0 := by
    simp_rw [← fun i ↦ (integral_sub (integrable_bellmanValue_weight M ν (idx i))
      (hJ_int (idx i))).symm, Finset.sum_sub_distrib]; linarith
  have h0 : 0 ≤ bellmanValue M 0 x₀ - J 0 x₀ := sub_nonneg.mpr (hJ_sub.le_bellmanValue 0 x₀)
  have hsum : 0 ≤ ∑ i : ι, ∫ x, (bellmanValue M (idx i) x - J (idx i) x) ∂ν :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ sub_nonneg.mpr (hJ_sub.le_bellmanValue _ x)
  exact ⟨by linarith, by linarith⟩

private lemma ae_eq_bellmanValue_of_sum_zero {N : ℕ} {M : KernelMDP X U N}
    [IsRegularMDP M] {ν : Measure X} [IsFiniteMeasure ν] {J : Fin (N + 1) → X → ℝ}
    (hJ_sub : IsBellmanSubharmonic M J) (hJ_int : ∀ k, Integrable (J k) ν)
    {ι : Type*} [Fintype ι] (idx : ι → Fin (N + 1))
    (h_sum : ∑ i : ι, ∫ x, (bellmanValue M (idx i) x - J (idx i) x) ∂ν = 0) (i : ι) :
    J (idx i) =ᵐ[ν] bellmanValue M (idx i) :=
  ((integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (hJ_sub.le_bellmanValue (idx i) x))
    ((integrable_bellmanValue_weight M ν (idx i)).sub (hJ_int (idx i)))).mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ integral_nonneg fun x ↦
      sub_nonneg.mpr (hJ_sub.le_bellmanValue (idx j) x))).mp h_sum i (Finset.mem_univ i))).mono
    fun _ hx ↦ (sub_eq_zero.mp hx).symm

section WeightedOptimality

variable {N : ℕ} {M : KernelMDP X U N} [IsRegularMDP M] {ν : Measure X}
  [IsFiniteMeasure ν] {x₀ : X} {J : Fin (N + 1) → X → ℝ}

/-- Any $\nu$-weighted Bellman LP optimizer satisfies $J_0(x_0) = J_0^\star(x_0)$. -/
theorem IsWeightedBellmanLPOptimal.eval_zero_eq (hJ : IsWeightedBellmanLPOptimal M ν x₀ J) :
    J 0 x₀ = bellmanValue M 0 x₀ :=
  (sub_eq_zero.mp (weighted_sum_sub_eq_zero hJ.subharmonic hJ.integrable_weight Fin.succ
    (hJ.le_objective _ (bellmanValue_isBellmanSubharmonic M)
      (integrable_bellmanValue_weight M ν))).1).symm

/-- Any $\nu$-weighted Bellman LP optimizer satisfies $J_{k+1} = J_{k+1}^\star$ $\nu$-a.e. -/
theorem IsWeightedBellmanLPOptimal.ae_eq_bellmanValue (hJ : IsWeightedBellmanLPOptimal M ν x₀ J)
    (k : Fin N) : J k.succ =ᵐ[ν] bellmanValue M k.succ :=
  ae_eq_bellmanValue_of_sum_zero hJ.subharmonic hJ.integrable_weight Fin.succ
    (weighted_sum_sub_eq_zero hJ.subharmonic hJ.integrable_weight Fin.succ
      (hJ.le_objective _ (bellmanValue_isBellmanSubharmonic M)
        (integrable_bellmanValue_weight M ν))).2 k

/-- For any $\nu$-weighted LP optimizer $J_{0:N}$,
$\nu(\{x \mid J_{k+1}(x) < J_{k+1}^\star(x)\}) = 0$. -/
theorem IsWeightedBellmanLPOptimal.measure_lt_bellmanValue_eq_zero
    (hJ : IsWeightedBellmanLPOptimal M ν x₀ J) (k : Fin N) :
    ν {x : X | J k.succ x < bellmanValue M k.succ x} = 0 :=
  measure_mono_null (fun _ hx ↦ ne_of_lt hx) (ae_iff.mp (hJ.ae_eq_bellmanValue k))

/-- If $\nu$ assigns strictly positive measure to nonempty open sets and both $J_{k+1}$ and
$J_{k+1}^\star$ are continuous, then $J_{k+1}(x) = J_{k+1}^\star(x)$ for all $x \in X$. -/
theorem IsWeightedBellmanLPOptimal.eq_of_continuous [TopologicalSpace X]
    (hν_open : ∀ s : Set X, IsOpen s → s.Nonempty → 0 < ν s)
    (hJ : IsWeightedBellmanLPOptimal M ν x₀ J) (k : Fin N) (hJ_cont : Continuous (J k.succ))
    (hV_cont : Continuous (bellmanValue M k.succ)) (x : X) :
    J k.succ x = bellmanValue M k.succ x := by
  refine le_antisymm (hJ.subharmonic.le_bellmanValue k.succ x) ?_; by_contra! h_lt
  have h_pos := hν_open _ (isOpen_lt hJ_cont hV_cont) ⟨x, h_lt⟩
  rw [hJ.measure_lt_bellmanValue_eq_zero k] at h_pos; exact lt_irrefl 0 h_pos

/-- Every optimizer of `fullWeightedBellmanObjective` agrees $\nu$-a.e. with `bellmanValue M`. -/
theorem IsFullWeightedBellmanLPOptimal.ae_eq_bellmanValue
    (hJ : IsFullWeightedBellmanLPOptimal M ν x₀ J) (k : Fin (N + 1)) :
    J k =ᵐ[ν] bellmanValue M k :=
  ae_eq_bellmanValue_of_sum_zero hJ.subharmonic hJ.integrable_weight id
    (weighted_sum_sub_eq_zero hJ.subharmonic hJ.integrable_weight id
      (hJ.le_objective _ (bellmanValue_isBellmanSubharmonic M)
        (integrable_bellmanValue_weight M ν))).2 k

/-- Every optimizer of `fullWeightedBellmanObjective` is also `IsWeightedBellmanLPOptimal`. -/
theorem IsFullWeightedBellmanLPOptimal.isWeightedBellmanLPOptimal
    (hJ : IsFullWeightedBellmanLPOptimal M ν x₀ J) : IsWeightedBellmanLPOptimal M ν x₀ J where
  subharmonic := hJ.subharmonic
  integrable_weight := hJ.integrable_weight
  le_objective J' hJ' hJ'_int := by
    have h0 : bellmanValue M 0 x₀ = J 0 x₀ := sub_eq_zero.mp (weighted_sum_sub_eq_zero
      hJ.subharmonic hJ.integrable_weight id (hJ.le_objective _
        (bellmanValue_isBellmanSubharmonic M) (integrable_bellmanValue_weight M ν))).1
    have h_sum : ∑ k : Fin N, ∫ x, bellmanValue M k.succ x ∂ν = ∑ k : Fin N, ∫ x, J k.succ x ∂ν :=
      Finset.sum_congr rfl fun k _ ↦ (integral_congr_ae (hJ.ae_eq_bellmanValue k.succ)).symm
    rw [show weightedBellmanObjective ν x₀ J = weightedBellmanObjective ν x₀ (bellmanValue M)
      by simp only [weightedBellmanObjective_def, h0, h_sum]]
    exact (bellmanValue_isWeightedBellmanLPOptimal M ν x₀).le_objective J' hJ' hJ'_int

end WeightedOptimality

end RegularWeightedLP

end WeightedLP

section RadonNikodymInvariance

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- Null-set invariance of Bochner integrals under absolute continuity $\mu \ll \nu$. -/
theorem integral_eq_of_ae_eq_of_absCont {μ ν : Measure X} {f₁ f₂ : X → ℝ}
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂) (h_ae : f₁ =ᵐ[ν] f₂)
    (hf₁_int : Integrable f₁ μ) (hμν : μ ≪ ν) :
    Integrable f₂ μ ∧ ∫ y, f₁ y ∂μ = ∫ y, f₂ y ∂μ :=
  let _ := hf₁_meas; let _ := hf₂_meas
  ⟨hf₁_int.congr (hμν.ae_eq h_ae), integral_congr_ae (hμν.ae_eq h_ae)⟩

/-- Existence and $\nu$-almost-everywhere uniqueness of nonnegative measurable Radon–Nikodym
transition densities for kernels dominated by a $\sigma$-finite measure $\nu$. -/
theorem exists_radonNikodymDensity_kernel {N : ℕ} (M : KernelMDP X U N)
    (ν : Measure X) [SigmaFinite ν] (h_ac : ∀ (x : X) (u : U), M.kernel (x, u) ≪ ν)
    (x : X) (u : U) :
    ∃ t : X → ℝ, Measurable t ∧ (∀ y : X, 0 ≤ t y) ∧
      (∀ B : Set X, MeasurableSet B → (M.kernel (x, u)).real B = ∫ y in B, t y ∂ν) ∧
      (∀ f : X → ℝ, Integrable f (M.kernel (x, u)) →
        ∫ y, f y ∂(M.kernel (x, u)) = ∫ y, f y * t y ∂ν) ∧
      (∀ t' : X → ℝ, Measurable t' → (∀ y : X, 0 ≤ t' y) →
        (∀ f : X → ℝ, Integrable f (M.kernel (x, u)) →
          ∫ y, f y ∂(M.kernel (x, u)) = ∫ y, f y * t' y ∂ν) → t' =ᵐ[ν] t) := by
  let μ : Measure X := M.kernel (x, u)
  let t : X → ℝ := fun y ↦ (μ.rnDeriv ν y).toReal
  have ht_int : Integrable t ν := by
    simpa [t] using (integrable_toReal_rnDeriv_mul_iff (h_ac x u)
      (f := fun _ : X ↦ (1 : ℝ))).mpr (integrable_const (1 : ℝ))
  have ht_set : ∀ B : Set X, MeasurableSet B → μ.real B = ∫ y in B, t y ∂ν := fun B hB ↦ by
    simpa [t, μ, setIntegral_const, smul_eq_mul] using
      (setIntegral_toReal_rnDeriv_mul (h_ac x u) (f := fun _ : X ↦ (1 : ℝ)) hB).symm
  refine ⟨t, (Measure.measurable_rnDeriv μ ν).ennreal_toReal, fun _ ↦ ENNReal.toReal_nonneg,
    ht_set, fun f _ ↦ by simpa [t, μ, mul_comm] using
      (integral_toReal_rnDeriv_mul (h_ac x u) (f := f)).symm, fun t' _ _ ht'_eq ↦ ?_⟩
  have ht'_int : Integrable t' ν := by
    have h1 : (1 : ℝ) = ∫ y, t' y ∂ν := by
      simpa [μ, Measure.real_def] using ht'_eq (fun _ ↦ 1) (integrable_const (1 : ℝ))
    by_contra h_not_int; rw [integral_undef h_not_int] at h1; norm_num at h1
  refine MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq t' t ht'_int ht_int fun B hB _ ↦ ?_
  have h_eq1 := ht'_eq (B.indicator (fun _ : X ↦ (1 : ℝ))) ((integrable_const (1 : ℝ)).indicator hB)
  rw [show (fun y ↦ B.indicator (fun _ : X ↦ (1 : ℝ)) y * t' y) = B.indicator t' from
    funext fun y ↦ by by_cases hy : y ∈ B <;> simp [hy],
    integral_indicator hB, integral_indicator hB] at h_eq1
  rw [← h_eq1, show ∫ _ in B, (1 : ℝ) ∂μ = μ.real B by simp [smul_eq_mul], ht_set B hB]

/-- Curried transition density family $t(x, u, y)$ for a kernel dominated by $\nu$. -/
theorem exists_radonNikodymDensity_kernel_family {N : ℕ} (M : KernelMDP X U N)
    (ν : Measure X) [SigmaFinite ν] (h_ac : ∀ (x : X) (u : U), M.kernel (x, u) ≪ ν) :
    ∃ t : X → U → X → ℝ, (∀ x u, Measurable (t x u)) ∧ (∀ x u y, 0 ≤ t x u y) ∧
      (∀ x u B, MeasurableSet B → (M.kernel (x, u)).real B = ∫ y in B, t x u y ∂ν) ∧
      (∀ x u (f : X → ℝ), Integrable f (M.kernel (x, u)) →
        ∫ y, f y ∂(M.kernel (x, u)) = ∫ y, f y * t x u y ∂ν) := by
  classical
  choose t ht_meas ht_nonneg ht_set ht_eq _ using exists_radonNikodymDensity_kernel M ν h_ac
  exact ⟨t, ht_meas, ht_nonneg, ht_set, ht_eq⟩

end RadonNikodymInvariance

section GreedyAndLexicographicLP

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

private lemma expectedTrajCost_zeroStage_eq_terminal {N : ℕ} (M : KernelMDP X U N)
    (cTerm : X → ℝ) (hcT_meas : Measurable cTerm) (π : DetMarkovPolicy X U N) (x : X) :
    expectedTrajCost (M.withCosts (fun _ _ _ ↦ 0) cTerm (fun _ _ ↦ measurable_const) hcT_meas)
      π x = expectedTrajTerminal M.kernel cTerm π x := by
  simp [expectedTrajCost_def, expectedTrajTerminal_def]

private lemma expectedTrajCost_withCosts_neg {N : ℕ} (M : KernelMDP X U N)
    (cStage : Fin N → X → U → ℝ) (hcS_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
    (cTerm : X → ℝ) (hcT_meas : Measurable cTerm) (π : DetMarkovPolicy X U N) (x : X) :
    expectedTrajCost (M.withCosts (fun j x' u ↦ -cStage j x' u) (fun x' ↦ -cTerm x')
      (fun j u ↦ (hcS_meas j u).neg) hcT_meas.neg) π x =
      -expectedTrajCost (M.withCosts cStage cTerm hcS_meas hcT_meas) π x := by
  simp only [expectedTrajCost_def, KernelMDP.withCosts_kernel,
    KernelMDP.withCosts_terminalCost, KernelMDP.withCosts_stageCost]
  rw [← integral_neg]; congr 1; ext ω; simp [Finset.sum_neg_distrib]; ring

private lemma policyEval_withCosts_neg :
    ∀ {N : ℕ} (M : KernelMDP X U N) (cStage : Fin N → X → U → ℝ)
      (hcS_meas : ∀ k u, Measurable fun x ↦ cStage k x u) (cTerm : X → ℝ)
      (hcT_meas : Measurable cTerm) (π : DetMarkovPolicy X U N) (k : Fin (N + 1)) (x : X),
      policyEval (M.withCosts (fun j x' u ↦ -cStage j x' u) (fun x' ↦ -cTerm x')
        (fun j u ↦ (hcS_meas j u).neg) hcT_meas.neg) π k x =
        -policyEval (M.withCosts cStage cTerm hcS_meas hcT_meas) π k x
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, M, cStage, hcS_meas, cTerm, hcT_meas, π, k, x => by
      have h_ih := policyEval_withCosts_neg M.tail (fun j ↦ cStage j.succ)
        (fun j ↦ hcS_meas j.succ) cTerm hcT_meas π.tail
      cases k using Fin.cases with
      | zero =>
          let Mneg := M.withCosts (fun j x' u ↦ -cStage j x' u) (fun x' ↦ -cTerm x')
            (fun j u ↦ (hcS_meas j u).neg) hcT_meas.neg
          let Mpos := M.withCosts cStage cTerm hcS_meas hcT_meas
          change policyEval Mneg π 0 x = -policyEval Mpos π 0 x
          rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl,
            policyEval_castSucc Mneg, policyEval_castSucc Mpos]
          simp only [Mneg, Mpos, KernelMDP.withCosts_stageCost,
            KernelMDP.withCosts_kernel, show (fun y ↦ policyEval Mneg π
              (0 : Fin (n + 1)).succ y) = fun y ↦ -policyEval Mpos π (0 : Fin (n + 1)).succ y
              from funext fun y ↦ h_ih 0 y, integral_neg]; ring
      | succ j => exact h_ih j x

section PolishGreedyLex

variable [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]

section WeightedGreedy

variable {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M] {ν : Measure X}
  [IsFiniteMeasure ν] (h_ac : ∀ x u, M.kernel (x, u) ≪ ν) {x₀ : X}
  {J : Fin (N + 1) → X → ℝ} (hJ : IsWeightedBellmanLPOptimal M ν x₀ J)
include h_ac hJ

/-- Under $T(\cdot \mid x, u) \ll \nu$, every $\nu$-weighted Bellman LP optimizer $J_{0:N}$ induces
the exact optimal state-action value function $Q_k^J(x, u) = Q_k^\star(x, u)$ everywhere. -/
theorem bellmanQ_eq_of_isWeightedBellmanLPOptimal (k : Fin N) (x : X) (u : U) :
    M.stageCost k x u + ∫ y, J k.succ y ∂(M.kernel (x, u)) = bellmanQ M k x u :=
  (bellmanQ_def M k x u).symm ▸ congrArg (M.stageCost k x u + ·)
    (integral_congr_ae ((h_ac x u).ae_eq (hJ.ae_eq_bellmanValue k)))

/-- Under $T(\cdot \mid x, u) \ll \nu$, $J$-greediness coincides with
`bellmanValue M`-greediness. -/
theorem isGreedyPolicy_iff_of_isWeightedBellmanLPOptimal (π : DetMarkovPolicy X U N) :
    IsBellmanGreedyPolicy M J π ↔ IsBellmanGreedyPolicy M (bellmanValue M) π := by
  simp only [isBellmanGreedyPolicy_iff]; refine forall₂_congr fun k x ↦ ?_
  rw [show (fun u : U ↦ M.stageCost k x u + ∫ y, J k.succ y ∂(M.kernel (x, u))) =
      fun u : U ↦ M.stageCost k x u + ∫ y, bellmanValue M k.succ y ∂(M.kernel (x, u)) from
    funext fun u ↦ by rw [bellmanQ_eq_of_isWeightedBellmanLPOptimal M h_ac hJ k x u, bellmanQ_def],
    bellmanQ_eq_of_isWeightedBellmanLPOptimal M h_ac hJ k x (π.act k x), bellmanQ_def]

/-- Existence of a greedy deterministic Markov policy for any $\nu$-weighted LP optimizer. -/
theorem exists_isGreedyPolicy_of_isWeightedBellmanLPOptimal :
    ∃ π : DetMarkovPolicy X U N, IsBellmanGreedyPolicy M J π :=
  (exists_isGreedyPolicy_bellmanValue M).elim fun π hπ ↦
    ⟨π, (isGreedyPolicy_iff_of_isWeightedBellmanLPOptimal M h_ac hJ π).mpr hπ⟩

/-- Every $J$-greedy deterministic Markov policy attains `bellmanValue M` at all steps. -/
theorem policyEval_eq_bellmanValue_of_isWeightedBellmanLPOptimal {π : DetMarkovPolicy X U N}
    (hπ : IsBellmanGreedyPolicy M J π) (k : Fin (N + 1)) (x : X) :
    policyEval M π k x = bellmanValue M k x :=
  policyEval_eq_bellmanValue_of_isGreedyPolicy M
    ((isGreedyPolicy_iff_of_isWeightedBellmanLPOptimal M h_ac hJ π).mp hπ) k x

/-- Every $J$-greedy deterministic Markov policy attains `bellmanValue M 0 x` in expectation. -/
theorem expectedTrajCost_eq_bellmanValue_of_isWeightedBellmanLPOptimal {π : DetMarkovPolicy X U N}
    (hπ : IsBellmanGreedyPolicy M J π) (x : X) : expectedTrajCost M π x = bellmanValue M 0 x :=
  expectedTrajCost_eq_bellmanValue_of_isGreedyPolicy M
    ((isGreedyPolicy_iff_of_isWeightedBellmanLPOptimal M h_ac hJ π).mp hπ) x

/-- Every $J$-greedy deterministic Markov policy is globally optimal over Markov policies. -/
theorem expectedTrajCost_le_of_isWeightedBellmanLPOptimal {π : DetMarkovPolicy X U N}
    (hπ : IsBellmanGreedyPolicy M J π) (π' : DetMarkovPolicy X U N) (x : X) :
    expectedTrajCost M π x ≤ expectedTrajCost M π' x :=
  (expectedTrajCost_eq_bellmanValue_of_isWeightedBellmanLPOptimal M h_ac hJ hπ x).trans_le
    (bellmanValue_zero_le_expectedTrajCost M π' x)

/-- Every $J$-greedy deterministic Markov policy is globally optimal over mixed policies. -/
theorem expectedTrajCost_le_mixed_of_isWeightedBellmanLPOptimal {π : DetMarkovPolicy X U N}
    (hπ : IsBellmanGreedyPolicy M J π)
    (νMix : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N)) (x : X) :
    expectedTrajCost M π x ≤ expectedMixedCost M νMix x :=
  (expectedTrajCost_eq_bellmanValue_of_isWeightedBellmanLPOptimal M h_ac hJ hπ x).trans_le
    (bellmanValue_zero_le_expectedMixedCost M νMix x)

/-- Every $J$-greedy deterministic Markov policy is globally optimal over causal policies. -/
theorem expectedTrajCost_le_causal_of_isWeightedBellmanLPOptimal {π : DetMarkovPolicy X U N}
    (hπ : IsBellmanGreedyPolicy M J π) (πC : CausalPolicy X U N) (x : X) :
    expectedTrajCost M π x ≤ expectedCausalCost M πC x :=
  (expectedTrajCost_eq_bellmanValue_of_isWeightedBellmanLPOptimal M h_ac hJ hπ x).trans_le
    (bellmanValue_zero_le_expectedCausalCost M πC x)

end WeightedGreedy

private lemma mem_caratheodoryArgminSet_bellmanQ_iff {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] (k : Fin N) (x : X) (u : U) :
    u ∈ caratheodoryArgminSet (bellmanQ M k) x ↔
      bellmanQ M k x u = sInf (Set.range fun u' : U ↦ bellmanQ M k x u') := by
  rw [mem_caratheodoryArgminSet_iff, ← bellmanValue_castSucc_eq_caratheodoryMinVal M k x,
    bellmanValue_castSucc M k x]
  refine ⟨fun h ↦ le_antisymm h ?_, fun h ↦ le_of_eq h⟩
  rw [← bellmanValue_castSucc M k x]; exact bellmanValue_le_bellmanQ M k x u

private lemma isGreedyPolicy_bellmanValue_iff_mem_argmin {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] (π : DetMarkovPolicy X U N) :
    IsBellmanGreedyPolicy M (bellmanValue M) π ↔
      ∀ (k : Fin N) (x : X), π.act k x ∈ caratheodoryArgminSet (bellmanQ M k) x := by
  simp only [isBellmanGreedyPolicy_iff, ← bellmanQ_def M, mem_caratheodoryArgminSet_bellmanQ_iff]

/-- Constrained secondary value functions $\widetilde{J}_k^{\,\star}$ minimizing a secondary
cumulative-plus-terminal cost objective over optimal action sets. -/
@[expose] noncomputable def lpLexMinVal :
    ∀ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M],
      (Fin N → X → U → ℝ) → (X → ℝ) → Fin (N + 1) → X → ℝ
  | 0, _, _, _, cTerm => fun _ ↦ cTerm
  | _ + 1, M, _, cStage, cTerm => fun k ↦
      let tailVal := lpLexMinVal M.tail (fun j ↦ cStage j.succ) cTerm
      Fin.cases (lexCaratheodoryMinVal (bellmanQ M 0)
        fun x u ↦ cStage 0 x u + ∫ y, tailVal 0 y ∂(M.kernel (x, u))) tailVal k

omit [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U] in
@[simp] theorem lpLexMinVal_last : ∀ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (cStage : Fin N → X → U → ℝ) (cTerm : X → ℝ) (x : X),
    lpLexMinVal M cStage cTerm (Fin.last N) x = cTerm x
  | 0, _, _, _, _, _ => rfl
  | _ + 1, M, _, cStage, cTerm, x => lpLexMinVal_last M.tail (fun j ↦ cStage j.succ) cTerm x

omit [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U] in
theorem lpLexMinVal_castSucc : ∀ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (cStage : Fin N → X → U → ℝ) (cTerm : X → ℝ) (k : Fin N) (x : X),
    lpLexMinVal M cStage cTerm k.castSucc x = lexCaratheodoryMinVal (bellmanQ M k)
      (fun x' u ↦ cStage k x' u + ∫ y, lpLexMinVal M cStage cTerm k.succ y ∂(M.kernel (x', u))) x
  | 0, _, _, _, _, k, _ => k.elim0
  | _ + 1, M, _, cStage, cTerm, k, x => by
      cases k using Fin.cases with
      | zero => rfl
      | succ j => exact lpLexMinVal_castSucc M.tail (fun i ↦ cStage i.succ) cTerm j x

private lemma lpLexMinVal_measurable_and_bounded :
    ∀ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M] (cStage : Fin N → X → U → ℝ),
      (∀ k u, Measurable fun x ↦ cStage k x u) → (∀ k x, Continuous (cStage k x)) →
      (∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C) →
      ∀ (cTerm : X → ℝ), Measurable cTerm → (∃ C : ℝ, ∀ x, |cTerm x| ≤ C) →
      (∀ k : Fin (N + 1), Measurable (lpLexMinVal M cStage cTerm k)) ∧
        ∃ C : ℝ, ∀ (k : Fin (N + 1)) (x : X), |lpLexMinVal M cStage cTerm k x| ≤ C
  | 0, _, _, _, _, _, _, cTerm, hcT_meas, hcT_bdd =>
      hcT_bdd.elim fun C hC ↦ ⟨fun _ ↦ hcT_meas, ⟨C, fun _ x ↦ hC x⟩⟩
  | _ + 1, M, hM, cStage, hcS_meas, hcS_cont, hcS_bdd, cTerm, hcT_meas, hcT_bdd => by
      obtain ⟨h_tm, C_t, hC_t⟩ := lpLexMinVal_measurable_and_bounded M.tail _
        (fun j ↦ hcS_meas j.succ) (fun j ↦ hcS_cont j.succ) (fun j ↦ hcS_bdd j.succ)
        cTerm hcT_meas hcT_bdd
      obtain ⟨C₀, hC₀⟩ := hcS_bdd 0
      let G₀ : X → U → ℝ := fun x u ↦ cStage 0 x u +
        ∫ y, lpLexMinVal M.tail (fun j ↦ cStage j.succ) cTerm 0 y ∂(M.kernel (x, u))
      have hG₀_c : ∀ x, Continuous (G₀ x) := fun x ↦ (hcS_cont 0 x).add
        (continuous_integral_of_setwise_continuous (fun u ↦ M.kernel (x, u))
          (hM.kernel_setwise_continuous x) (h_tm 0) ⟨C_t, hC_t 0⟩)
      have hG₀_b : ∀ x u, |G₀ x u| ≤ C₀ + max C_t 0 := fun x u ↦
        (abs_add_le _ _).trans (add_le_add (hC₀ x u) (abs_integral_le_of_bounded _ (hC_t 0)))
      refine ⟨Fin.cases (measurable_lexCaratheodoryMinVal (bellmanQ M 0) G₀
        (measurable_bellmanQ M 0) (continuous_bellmanQ M 0) (fun u ↦ (hcS_meas 0 u).add
          ((MeasureTheory.StronglyMeasurable.integral_kernel
            (h_tm 0).stronglyMeasurable).measurable.comp
            (measurable_id.prodMk measurable_const))) hG₀_c) h_tm,
        ⟨max (C₀ + max C_t 0) C_t, Fin.cases (fun x ↦ (nonempty_caratheodoryArgminSet (bellmanQ M 0)
          (continuous_bellmanQ M 0) x).elim fun u₀ hu₀ ↦ (abs_le.mpr ⟨le_csInf ⟨G₀ x u₀,
            Set.mem_image_of_mem (G₀ x) hu₀⟩ (by rintro _ ⟨v, _, rfl⟩; exact (abs_le.mp
              (hG₀_b x v)).1), (lexCaratheodoryMinVal_le (bellmanQ M 0) G₀ hG₀_c x hu₀).trans
            (abs_le.mp (hG₀_b x u₀)).2⟩).trans (le_max_left _ _))
          (fun j x ↦ (hC_t j x).trans (le_max_right _ _))⟩⟩

/-- Secondary state-action value function
$G_k(x, u) = c_k(x, u) + \int \widetilde{J}_{k+1}^\star\,dT$. -/
@[expose] noncomputable def lpLexMinQ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (cStage : Fin N → X → U → ℝ) (cTerm : X → ℝ) (k : Fin N) (x : X) (u : U) : ℝ :=
  cStage k x u + ∫ y, lpLexMinVal M cStage cTerm k.succ y ∂(M.kernel (x, u))

/-- Constrained secondary value functions $\widetilde{J}_k^{\,\max}$ maximizing a secondary
cumulative-plus-terminal cost objective over optimal action sets. -/
@[expose] noncomputable def lpLexMaxVal {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (cStage : Fin N → X → U → ℝ) (cTerm : X → ℝ) (k : Fin (N + 1)) (x : X) : ℝ :=
  -lpLexMinVal M (fun j x' u ↦ -cStage j x' u) (fun x' ↦ -cTerm x') k x

section LexCostContext

variable {N : ℕ} (M : KernelMDP X U N) [hM : IsRegularMDP M]
  (cStage : Fin N → X → U → ℝ) (hcS_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
  (hcS_cont : ∀ k x, Continuous (cStage k x))
  (hcS_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C)
  (cTerm : X → ℝ) (hcT_meas : Measurable cTerm) (hcT_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
include hcS_meas hcS_cont hcS_bdd hcT_meas hcT_bdd

theorem measurable_lpLexMinVal (k : Fin (N + 1)) : Measurable (lpLexMinVal M cStage cTerm k) :=
  (lpLexMinVal_measurable_and_bounded M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd).1 k

theorem bounded_lpLexMinVal :
    ∃ C : ℝ, ∀ (k : Fin (N + 1)) (x : X), |lpLexMinVal M cStage cTerm k x| ≤ C :=
  (lpLexMinVal_measurable_and_bounded M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd).2

theorem measurable_lpLexMinQ (k : Fin N) (u : U) :
    Measurable fun x ↦ lpLexMinQ M cStage cTerm k x u := (hcS_meas k u).add
  ((MeasureTheory.StronglyMeasurable.integral_kernel (measurable_lpLexMinVal M cStage hcS_meas
    hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd k.succ).stronglyMeasurable).measurable.comp
    (measurable_id.prodMk measurable_const))

theorem continuous_lpLexMinQ (k : Fin N) (x : X) : Continuous (lpLexMinQ M cStage cTerm k x) :=
  (bounded_lpLexMinVal M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd).elim fun C hC ↦
    (hcS_cont k x).add (continuous_integral_of_setwise_continuous (fun u ↦ M.kernel (x, u))
      (hM.kernel_setwise_continuous x) (measurable_lpLexMinVal M cStage hcS_meas hcS_cont hcS_bdd
        cTerm hcT_meas hcT_bdd k.succ) ⟨C, hC k.succ⟩)

/-- Measurable deterministic Markov policy `lpLexMinPolicy` selecting optimal actions that
lexicographically minimize a secondary cumulative-plus-terminal cost objective. -/
@[expose] noncomputable def lpLexMinPolicy : DetMarkovPolicy X U N where
  act k := lexCaratheodorySelector (bellmanQ M k) (lpLexMinQ M cStage cTerm k)
    (measurable_bellmanQ M k) (continuous_bellmanQ M k)
    (measurable_lpLexMinQ M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd k)
    (continuous_lpLexMinQ M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd k)
  measurable_act _ := measurable_lexCaratheodorySelector _ _ _ _ _ _

/-- `lpLexMinPolicy` is greedy with respect to `bellmanValue M`. -/
theorem isGreedyPolicy_bellmanValue_lpLexMinPolicy : IsBellmanGreedyPolicy M (bellmanValue M)
    (lpLexMinPolicy M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd) :=
  (isGreedyPolicy_bellmanValue_iff_mem_argmin M _).mpr fun k x ↦
    lexCaratheodorySelector_mem_argmin (bellmanQ M k) (lpLexMinQ M cStage cTerm k)
      (measurable_bellmanQ M k) (continuous_bellmanQ M k)
      (measurable_lpLexMinQ M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd k)
      (continuous_lpLexMinQ M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd k) x

/-- Secondary policy evaluation under `lpLexMinPolicy` equals `lpLexMinVal`. -/
theorem policyEval_lpLexMinPolicy (k : Fin (N + 1)) (x : X) :
    policyEval (M.withCosts cStage cTerm hcS_meas hcT_meas)
      (lpLexMinPolicy M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd) k x =
      lpLexMinVal M cStage cTerm k x := by
  induction k using Fin.reverseInduction generalizing x with
  | last => simp [policyEval_last]
  | cast j ih =>
      rw [policyEval_castSucc, lpLexMinVal_castSucc]
      simp only [KernelMDP.withCosts_stageCost, KernelMDP.withCosts_kernel, ih]
      exact lexCaratheodorySelector_spec (bellmanQ M j) (lpLexMinQ M cStage cTerm j)
        (measurable_bellmanQ M j) (continuous_bellmanQ M j)
        (measurable_lpLexMinQ M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd j)
        (continuous_lpLexMinQ M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd j) x

private lemma lpLexMinVal_le_policyEval {π : DetMarkovPolicy X U N}
    (hπ : ∀ (k : Fin N) (x : X), π.act k x ∈ caratheodoryArgminSet (bellmanQ M k) x)
    (k : Fin (N + 1)) (x : X) : lpLexMinVal M cStage cTerm k x ≤
      policyEval (M.withCosts cStage cTerm hcS_meas hcT_meas) π k x := by
  induction k using Fin.reverseInduction generalizing x with
  | last => simp [policyEval_last]
  | cast j ih =>
      rw [lpLexMinVal_castSucc, policyEval_castSucc]
      exact (bounded_lpLexMinVal M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd).elim
        fun C_v hC_v ↦ (bounded_policyEval (M.withCosts cStage cTerm hcS_meas hcT_meas) hcS_bdd
          hcT_bdd π).elim fun C_pe hC_pe ↦ (lexCaratheodoryMinVal_le (bellmanQ M j)
            (lpLexMinQ M cStage cTerm j) (continuous_lpLexMinQ M cStage hcS_meas hcS_cont hcS_bdd
              cTerm hcT_meas hcT_bdd j) x (hπ j x)).trans (add_le_add le_rfl (integral_mono
                (integrable_of_bounded_measurable _ (measurable_lpLexMinVal M cStage hcS_meas
                  hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd j.succ) ⟨C_v, hC_v j.succ⟩)
                (integrable_of_bounded_measurable _ (measurable_policyEval _ hcS_cont π j.succ)
                  ⟨C_pe, hC_pe j.succ⟩) ih))

/-- Measurable deterministic Markov policy `lpLexMaxPolicy` selecting optimal actions that
lexicographically maximize a secondary cumulative-plus-terminal cost objective. -/
@[expose] noncomputable def lpLexMaxPolicy : DetMarkovPolicy X U N :=
  lpLexMinPolicy M (fun j x u ↦ -cStage j x u) (fun j u ↦ (hcS_meas j u).neg)
    (fun j x ↦ (hcS_cont j x).neg)
    (fun j ↦ (hcS_bdd j).elim fun C hC ↦ ⟨C, fun x u ↦ (abs_neg _).trans_le (hC x u)⟩)
    (fun x ↦ -cTerm x) hcT_meas.neg
    (hcT_bdd.elim fun C hC ↦ ⟨C, fun x ↦ (abs_neg _).trans_le (hC x)⟩)

/-- `lpLexMaxPolicy` is greedy with respect to `bellmanValue M`. -/
theorem isGreedyPolicy_bellmanValue_lpLexMaxPolicy : IsBellmanGreedyPolicy M (bellmanValue M)
    (lpLexMaxPolicy M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd) :=
  isGreedyPolicy_bellmanValue_lpLexMinPolicy M _ _ _ _ _ _ _

/-- Secondary policy evaluation under `lpLexMaxPolicy` equals `lpLexMaxVal`. -/
theorem policyEval_lpLexMaxPolicy (k : Fin (N + 1)) (x : X) :
    policyEval (M.withCosts cStage cTerm hcS_meas hcT_meas)
      (lpLexMaxPolicy M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd) k x =
      lpLexMaxVal M cStage cTerm k x := by
  rw [← neg_neg (policyEval _ _ k x),
    ← policyEval_withCosts_neg M cStage hcS_meas cTerm hcT_meas _ k x]
  exact congrArg Neg.neg (policyEval_lpLexMinPolicy M _ _ _ _ _ _ _ k x)

end LexCostContext

section WeightedLexContext

variable {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M] {ν : Measure X}
  [IsFiniteMeasure ν] (h_ac : ∀ x u, M.kernel (x, u) ≪ ν) {x₀ : X}
  {J : Fin (N + 1) → X → ℝ} (hJ : IsWeightedBellmanLPOptimal M ν x₀ J)
  (cStage : Fin N → X → U → ℝ) (hcS_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
  (hcS_cont : ∀ k x, Continuous (cStage k x))
  (hcS_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C)
  (cTerm : X → ℝ) (hcT_meas : Measurable cTerm) (hcT_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
include h_ac hJ hcS_meas hcS_cont hcS_bdd hcT_meas hcT_bdd

/-- Under $T(\cdot \mid x, u) \ll \nu$, `lpLexMinPolicy` is greedy for any $\nu$-weighted LP
optimizer $J_{0:N}$. -/
theorem isGreedyPolicy_lpLexMinPolicy : IsBellmanGreedyPolicy M J
    (lpLexMinPolicy M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd) :=
  (isGreedyPolicy_iff_of_isWeightedBellmanLPOptimal M h_ac hJ _).mpr
    (isGreedyPolicy_bellmanValue_lpLexMinPolicy M _ _ _ _ _ _ _)

/-- Under $T(\cdot \mid x, u) \ll \nu$, `lpLexMinPolicy` attains primary optimality. -/
theorem expectedTrajCost_lpLexMinPolicy_eq_bellmanValue (x : X) : expectedTrajCost M
    (lpLexMinPolicy M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd) x =
    bellmanValue M 0 x := expectedTrajCost_eq_bellmanValue_of_isWeightedBellmanLPOptimal M h_ac hJ
  (isGreedyPolicy_lpLexMinPolicy M h_ac hJ _ _ _ _ _ _ _) x

/-- Under $T(\cdot \mid x, u) \ll \nu$, `lpLexMinPolicy` minimizes secondary expected cumulative
cost over all $J$-greedy deterministic Markov policies. -/
theorem expectedTrajCost_lpLexMinPolicy_le {π : DetMarkovPolicy X U N}
    (hπ : IsBellmanGreedyPolicy M J π) (x : X) :
    expectedTrajCost (M.withCosts cStage cTerm hcS_meas hcT_meas)
      (lpLexMinPolicy M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd) x ≤
      expectedTrajCost (M.withCosts cStage cTerm hcS_meas hcT_meas) π x := by
  let M2 := M.withCosts cStage cTerm hcS_meas hcT_meas
  rw [← policyEval_zero_eq_expectedTrajCost M2 hcS_cont hcS_bdd hcT_bdd _ x,
    ← policyEval_zero_eq_expectedTrajCost M2 hcS_cont hcS_bdd hcT_bdd π x,
    policyEval_lpLexMinPolicy]
  exact lpLexMinVal_le_policyEval M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd
    ((isGreedyPolicy_bellmanValue_iff_mem_argmin M π).mp
      ((isGreedyPolicy_iff_of_isWeightedBellmanLPOptimal M h_ac hJ π).mp hπ)) 0 x

/-- Under $T(\cdot \mid x, u) \ll \nu$, `lpLexMaxPolicy` is greedy for any $\nu$-weighted LP
optimizer $J_{0:N}$. -/
theorem isGreedyPolicy_lpLexMaxPolicy : IsBellmanGreedyPolicy M J
    (lpLexMaxPolicy M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd) :=
  isGreedyPolicy_lpLexMinPolicy M h_ac hJ _ _ _ _ _ _ _

/-- Under $T(\cdot \mid x, u) \ll \nu$, `lpLexMaxPolicy` attains primary optimality. -/
theorem expectedTrajCost_lpLexMaxPolicy_eq_bellmanValue (x : X) : expectedTrajCost M
    (lpLexMaxPolicy M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd) x =
    bellmanValue M 0 x := expectedTrajCost_lpLexMinPolicy_eq_bellmanValue M h_ac hJ _ _ _ _ _ _ _ x

/-- Under $T(\cdot \mid x, u) \ll \nu$, `lpLexMaxPolicy` maximizes secondary expected cumulative
cost over all $J$-greedy deterministic Markov policies. -/
theorem le_expectedTrajCost_lpLexMaxPolicy {π : DetMarkovPolicy X U N}
    (hπ : IsBellmanGreedyPolicy M J π) (x : X) :
    expectedTrajCost (M.withCosts cStage cTerm hcS_meas hcT_meas) π x ≤
      expectedTrajCost (M.withCosts cStage cTerm hcS_meas hcT_meas)
        (lpLexMaxPolicy M cStage hcS_meas hcS_cont hcS_bdd cTerm hcT_meas hcT_bdd) x :=
  neg_le_neg_iff.mp ((expectedTrajCost_withCosts_neg M cStage hcS_meas cTerm hcT_meas _ x).symm ▸
    (expectedTrajCost_withCosts_neg M cStage hcS_meas cTerm hcT_meas π x).symm ▸
    expectedTrajCost_lpLexMinPolicy_le M h_ac hJ (fun j x' u ↦ -cStage j x' u)
      (fun j u ↦ (hcS_meas j u).neg) (fun j x' ↦ (hcS_cont j x').neg)
      (fun j ↦ (hcS_bdd j).elim fun C hC ↦ ⟨C, fun x u ↦ (abs_neg _).trans_le (hC x u)⟩)
      (fun x' ↦ -cTerm x') hcT_meas.neg (hcT_bdd.elim fun C hC ↦
        ⟨C, fun x ↦ (abs_neg _).trans_le (hC x)⟩) hπ x)

end WeightedLexContext

/-- Under $T(\cdot \mid x, u) \ll \nu$, `lpLexMinPolicy` with zero secondary stage cost
minimizes secondary expected terminal cost over all $J$-greedy deterministic Markov policies. -/
theorem expectedTrajTerminal_lpLexMinPolicy_le {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] {ν : Measure X} [IsFiniteMeasure ν] (h_ac : ∀ x u, M.kernel (x, u) ≪ ν)
    {x₀ : X} {J : Fin (N + 1) → X → ℝ} (hJ : IsWeightedBellmanLPOptimal M ν x₀ J)
    (cTerm : X → ℝ) (hcT_meas : Measurable cTerm) (hcT_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
    {π : DetMarkovPolicy X U N} (hπ : IsBellmanGreedyPolicy M J π) (x : X) :
    expectedTrajTerminal M.kernel cTerm (lpLexMinPolicy M (fun _ _ _ ↦ 0)
      (fun _ _ ↦ measurable_const) (fun _ _ ↦ continuous_const)
      (fun _ ↦ ⟨0, fun _ _ ↦ by norm_num⟩) cTerm hcT_meas hcT_bdd) x ≤
      expectedTrajTerminal M.kernel cTerm π x := by
  rw [← expectedTrajCost_zeroStage_eq_terminal M cTerm hcT_meas _ x,
    ← expectedTrajCost_zeroStage_eq_terminal M cTerm hcT_meas π x]
  exact expectedTrajCost_lpLexMinPolicy_le M h_ac hJ _ _ _ _ cTerm hcT_meas hcT_bdd hπ x

/-- Under $T(\cdot \mid x, u) \ll \nu$, `lpLexMaxPolicy` with zero secondary stage cost
maximizes secondary expected terminal cost over all $J$-greedy deterministic Markov policies. -/
theorem le_expectedTrajTerminal_lpLexMaxPolicy {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] {ν : Measure X} [IsFiniteMeasure ν] (h_ac : ∀ x u, M.kernel (x, u) ≪ ν)
    {x₀ : X} {J : Fin (N + 1) → X → ℝ} (hJ : IsWeightedBellmanLPOptimal M ν x₀ J)
    (cTerm : X → ℝ) (hcT_meas : Measurable cTerm) (hcT_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
    {π : DetMarkovPolicy X U N} (hπ : IsBellmanGreedyPolicy M J π) (x : X) :
    expectedTrajTerminal M.kernel cTerm π x ≤ expectedTrajTerminal M.kernel cTerm
      (lpLexMaxPolicy M (fun _ _ _ ↦ 0) (fun _ _ ↦ measurable_const) (fun _ _ ↦ continuous_const)
        (fun _ ↦ ⟨0, fun _ _ ↦ by norm_num⟩) cTerm hcT_meas hcT_bdd) x := by
  rw [← expectedTrajCost_zeroStage_eq_terminal M cTerm hcT_meas π x,
    ← expectedTrajCost_zeroStage_eq_terminal M cTerm hcT_meas _ x]
  exact le_expectedTrajCost_lpLexMaxPolicy M h_ac hJ _ _ _ _ cTerm hcT_meas hcT_bdd hπ x

end PolishGreedyLex

end GreedyAndLexicographicLP

end ProbabilityTheory
