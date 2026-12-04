module

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Dynamic Welfarist Criteria, MDP Occupancy Measures, and Dissipative MPC

Reusable dynamic social-choice and optimal-control foundations over finite probability spaces,
finite-horizon multi-agent MDPs, and discrete-time nonlinear dynamical systems:

1. **Dynamic welfarist criteria (`sceWelfare`, `secWelfare`, `cesWelfare`, `ecsWelfare`)**:
   intertemporal/stochastic social cost aggregators, linear coincidence, and Jensen inequalities.
2. **Finite-horizon multi-agent MDPs and occupancy measures (`FiniteHorizonMDP`,
   `MarkovPolicy`, `HistoryPolicy`, `trajPMF`, `occupancyMeasure`, `IsFeasibleOccupancy`,
   `reconstructPolicy`, `augmentedMDP`)**: trajectory distribution, feasibility, Markovian policy
   reconstruction, `SEC`/`SCE`/`CES` reductions, and cumulative-cost state augmentation for `ECS`.
3. **Dissipative welfarist economic MPC (`IsStrictlyDissipative`, `rotatedStageCost`,
   `sum_rotatedStageCost_eq`, `tendsto_norm_sub_of_rotated_descent`,
   `lyapunovStable_of_rotated_descent`, `averaged_welfare_liminf_le`)**: strict dissipativity,
   rotated stage-cost telescoping along `PaperLib.Dynamics.stateRollout`, stability, and welfare
   bounds.
4. **Canonical benchmarks**: non-degenerate convex separation and MDP benchmarks.

## Main declarations

- `PaperLib.SocialChoice.sceWelfare`, `PaperLib.SocialChoice.secWelfare`,
  `PaperLib.SocialChoice.cesWelfare`, `PaperLib.SocialChoice.ecsWelfare`,
  `PaperLib.SocialChoice.sceWelfare_eq_secWelfare_of_linear`,
  `PaperLib.SocialChoice.secWelfare_eq_cesWelfare_of_linear`,
  `PaperLib.SocialChoice.cesWelfare_eq_ecsWelfare_of_linear`,
  `PaperLib.SocialChoice.sceWelfare_le_secWelfare_of_convex`,
  `PaperLib.SocialChoice.cesWelfare_le_ecsWelfare_of_convex`,
  `PaperLib.SocialChoice.FiniteHorizonMDP`, `PaperLib.SocialChoice.MarkovPolicy`,
  `PaperLib.SocialChoice.HistoryPolicy`, `PaperLib.SocialChoice.MarkovPolicy.toHistoryPolicy`,
  `PaperLib.SocialChoice.nextStateDist`, `PaperLib.SocialChoice.prefixTrajPMF`,
  `PaperLib.SocialChoice.trajPMF`, `PaperLib.SocialChoice.occupancyMeasure`,
  `PaperLib.SocialChoice.IsFeasibleOccupancy`, `PaperLib.SocialChoice.occupancyMeasure_isFeasible`,
  `PaperLib.SocialChoice.reconstructPolicy`,
  `PaperLib.SocialChoice.occupancyMeasure_reconstructPolicy_eq`,
  `PaperLib.SocialChoice.secWelfare_eq_occupancy_sum`,
  `PaperLib.SocialChoice.sceWelfare_eq_occupancy_sum`,
  `PaperLib.SocialChoice.cesWelfare_eq_occupancy_sum`, `PaperLib.SocialChoice.augmentedMDP`,
  `PaperLib.SocialChoice.augmentPolicy`, `PaperLib.SocialChoice.augmentTraj`,
  `PaperLib.SocialChoice.deaugmentPolicy`, `PaperLib.SocialChoice.augmentedOccupancy`,
  `PaperLib.SocialChoice.ecsWelfare_eq_augmented_terminal`,
  `PaperLib.SocialChoice.ecsWelfare_eq_augmented_terminal_traj`,
  `PaperLib.SocialChoice.ecsWelfare_eq_augmented_terminal_markov`,
  `PaperLib.SocialChoice.exists_markovPolicy_augmented_ecsWelfare`,
  `PaperLib.SocialChoice.IsStrictlyDissipative`, `PaperLib.SocialChoice.rotatedStageCost`,
  `PaperLib.SocialChoice.rotatedStageCost_nonneg_of_isStrictlyDissipative`,
  `PaperLib.SocialChoice.rotatedStageCost_steadyState`,
  `PaperLib.SocialChoice.sum_rotatedStageCost_eq`,
  `PaperLib.SocialChoice.tendsto_norm_sub_of_rotated_descent`,
  `PaperLib.SocialChoice.lyapunovStable_of_rotated_descent`,
  `PaperLib.SocialChoice.averaged_welfare_liminf_le_ereal`,
  `PaperLib.SocialChoice.averaged_welfare_liminf_le`,
  `PaperLib.SocialChoice.exists_strict_dynamicWelfare_convex_gap`,
  `PaperLib.SocialChoice.benchmarkMDP`.

## References

- E. Altman, *Constrained Markov Decision Processes*, Chapman & Hall/CRC, 1999.
- D. Angeli, R. Amrit, J. B. Rawlings, *IEEE Trans. Automat. Control* 57 (2012),
  doi:10.1109/tac.2011.2179349.
- L. Grüne, M. A. Müller, *Systems Control Lett.* 90 (2016), 45–53.
- L. Grüne, J. Pannek, *Nonlinear Model Predictive Control*, 2011, doi:10.1007/978-0-85729-501-9.
- M. L. Puterman, *Markov Decision Processes*, Wiley, 1994, doi:10.1002/9780470316887.
- A. K. Sen, *Econometrica* 45 (1977), doi:10.2307/1913287.
-/

public section

namespace PaperLib.SocialChoice

/-! ### 1. Dynamic welfarist criteria (`SCE`, `SEC`, `CES`, `ECS`) -/

section DynamicCriteria

variable {Ω N : Type*} [Fintype Ω] {T : ℕ}

/-- Sum-Composition-Expectation (`SCE`) dynamic welfare. -/
noncomputable def sceWelfare (C : (N → ℝ) → ℝ) (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) : ℝ :=
  ∑ t : Fin T, C (fun i ↦ ∑ ω : Ω, (μ ω).toReal * J ω t i)

theorem sceWelfare_def (C : (N → ℝ) → ℝ) (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) :
    sceWelfare C μ J = ∑ t : Fin T, C (fun i ↦ ∑ ω : Ω, (μ ω).toReal * J ω t i) := by rfl
@[simp, grind =] lemma sceWelfare_apply (C : (N → ℝ) → ℝ) (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) :
    sceWelfare C μ J = ∑ t : Fin T, C (fun i ↦ ∑ ω : Ω, (μ ω).toReal * J ω t i) := by rfl

/-- Sum-Expectation-Composition (`SEC`) dynamic welfare. -/
noncomputable def secWelfare (C : (N → ℝ) → ℝ) (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ ω : Ω, (μ ω).toReal * C (fun i ↦ J ω t i)

theorem secWelfare_def (C : (N → ℝ) → ℝ) (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) :
    secWelfare C μ J = ∑ t : Fin T, ∑ ω : Ω, (μ ω).toReal * C (fun i ↦ J ω t i) := by rfl
@[simp, grind =] lemma secWelfare_apply (C : (N → ℝ) → ℝ) (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) :
    secWelfare C μ J = ∑ t : Fin T, ∑ ω : Ω, (μ ω).toReal * C (fun i ↦ J ω t i) := by rfl

/-- Composition-Expectation-Sum (`CES`) dynamic welfare. -/
noncomputable def cesWelfare (C : (N → ℝ) → ℝ) (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) : ℝ :=
  C (fun i ↦ ∑ ω : Ω, (μ ω).toReal * ∑ t : Fin T, J ω t i)

theorem cesWelfare_def (C : (N → ℝ) → ℝ) (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) :
    cesWelfare C μ J = C (fun i ↦ ∑ ω : Ω, (μ ω).toReal * ∑ t : Fin T, J ω t i) := by rfl
@[simp, grind =] lemma cesWelfare_apply (C : (N → ℝ) → ℝ) (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) :
    cesWelfare C μ J = C (fun i ↦ ∑ ω : Ω, (μ ω).toReal * ∑ t : Fin T, J ω t i) := by rfl

/-- Expectation-Composition-Sum (`ECS`) dynamic welfare. -/
noncomputable def ecsWelfare (C : (N → ℝ) → ℝ) (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) : ℝ :=
  ∑ ω : Ω, (μ ω).toReal * C (fun i ↦ ∑ t : Fin T, J ω t i)

theorem ecsWelfare_def (C : (N → ℝ) → ℝ) (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) :
    ecsWelfare C μ J = ∑ ω : Ω, (μ ω).toReal * C (fun i ↦ ∑ t : Fin T, J ω t i) := by rfl
@[simp, grind =] lemma ecsWelfare_apply (C : (N → ℝ) → ℝ) (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) :
    ecsWelfare C μ J = ∑ ω : Ω, (μ ω).toReal * C (fun i ↦ ∑ t : Fin T, J ω t i) := by rfl

/-- Total real probability mass of a `PMF` over a finite type equals `1`. -/
theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top μ a)]
  have hsum : ∑ a : α, μ a = 1 :=
    (tsum_eq_sum (s := Finset.univ) fun a ha ↦ (ha (Finset.mem_univ a)).elim).symm.trans
      μ.tsum_coe
  rw [hsum, ENNReal.toReal_one]

private lemma sum_toReal_smul_eq (μ : PMF Ω) (f : Ω → N → ℝ) :
    (fun i ↦ ∑ ω : Ω, (μ ω).toReal * f ω i) = ∑ ω : Ω, (μ ω).toReal • f ω :=
  funext fun i ↦ by simp [Finset.sum_apply, smul_eq_mul]

private lemma linear_map_sum_toReal (L : (N → ℝ) →ₗ[ℝ] ℝ) (μ : PMF Ω) (f : Ω → N → ℝ) :
    L (fun i ↦ ∑ ω : Ω, (μ ω).toReal * f ω i) = ∑ ω : Ω, (μ ω).toReal * L (f ω) := by
  rw [sum_toReal_smul_eq, map_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ (map_smul L _ _).trans (smul_eq_mul _ _)

/-- Under an `ℝ`-linear social cost aggregator `C`, `SCE` equals `SEC`. -/
theorem sceWelfare_eq_secWelfare_of_linear (C : (N → ℝ) → ℝ)
    (hadd : ∀ u v, C (u + v) = C u + C v) (hsmul : ∀ (a : ℝ) u, C (a • u) = a * C u)
    (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) : sceWelfare C μ J = secWelfare C μ J :=
  Finset.sum_congr rfl fun t _ ↦ linear_map_sum_toReal
    { toFun := C, map_add' := hadd, map_smul' := hsmul } μ (fun ω i ↦ J ω t i)

/-- Under an `ℝ`-linear social cost aggregator `C`, `SEC` equals `CES`. -/
theorem secWelfare_eq_cesWelfare_of_linear (C : (N → ℝ) → ℝ)
    (hadd : ∀ u v, C (u + v) = C u + C v) (hsmul : ∀ (a : ℝ) u, C (a • u) = a * C u)
    (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) : secWelfare C μ J = cesWelfare C μ J := by
  let L : (N → ℝ) →ₗ[ℝ] ℝ := { toFun := C, map_add' := hadd, map_smul' := hsmul }
  rw [← sceWelfare_eq_secWelfare_of_linear C hadd hsmul, sceWelfare_apply, cesWelfare_apply]
  change ∑ t : Fin T, L (fun i ↦ ∑ ω : Ω, (μ ω).toReal * J ω t i) =
    L (fun i ↦ ∑ ω : Ω, (μ ω).toReal * ∑ t : Fin T, J ω t i)
  rw [← map_sum]; refine congrArg L (funext fun i ↦ ?_); rw [Finset.sum_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ ↦ (Finset.mul_sum _ _ _).symm

/-- Under an `ℝ`-linear social cost aggregator `C`, `CES` equals `ECS`. -/
theorem cesWelfare_eq_ecsWelfare_of_linear (C : (N → ℝ) → ℝ)
    (hadd : ∀ u v, C (u + v) = C u + C v) (hsmul : ∀ (a : ℝ) u, C (a • u) = a * C u)
    (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) : cesWelfare C μ J = ecsWelfare C μ J :=
  linear_map_sum_toReal { toFun := C, map_add' := hadd, map_smul' := hsmul } μ
    (fun ω i ↦ ∑ t : Fin T, J ω t i)

/-- Under an `ℝ`-linear social cost aggregator `C`, `SCE` equals `ECS`. -/
theorem sceWelfare_eq_ecsWelfare_of_linear (C : (N → ℝ) → ℝ)
    (hadd : ∀ u v, C (u + v) = C u + C v) (hsmul : ∀ (a : ℝ) u, C (a • u) = a * C u)
    (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) : sceWelfare C μ J = ecsWelfare C μ J :=
  (sceWelfare_eq_secWelfare_of_linear C hadd hsmul μ J).trans
    ((secWelfare_eq_cesWelfare_of_linear C hadd hsmul μ J).trans
      (cesWelfare_eq_ecsWelfare_of_linear C hadd hsmul μ J))

/-- Jensen's inequality for dynamic social costs: `sceWelfare C μ J ≤ secWelfare C μ J`. -/
theorem sceWelfare_le_secWelfare_of_convex {C : (N → ℝ) → ℝ}
    (hc : ConvexOn ℝ Set.univ C) (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) :
    sceWelfare C μ J ≤ secWelfare C μ J := by
  rw [sceWelfare_apply, secWelfare_apply]; refine Finset.sum_le_sum fun t _ ↦ ?_
  have hj := hc.map_sum_le (fun _ _ ↦ ENNReal.toReal_nonneg) (pmf_sum_toReal_eq_one μ)
    (fun _ _ ↦ Set.mem_univ _) (p := fun ω i ↦ J ω t i)
  rw [sum_toReal_smul_eq]; exact hj.trans_eq (Finset.sum_congr rfl fun ω _ ↦ smul_eq_mul _ _)

/-- Jensen's inequality for cumulative dynamic social costs: `cesWelfare C μ J ≤ ecsWelfare C μ J`.
-/
theorem cesWelfare_le_ecsWelfare_of_convex {C : (N → ℝ) → ℝ}
    (hc : ConvexOn ℝ Set.univ C) (μ : PMF Ω) (J : Ω → Fin T → N → ℝ) :
    cesWelfare C μ J ≤ ecsWelfare C μ J := by
  rw [cesWelfare_apply, ecsWelfare_apply, sum_toReal_smul_eq]
  have hj := hc.map_sum_le (fun _ _ ↦ ENNReal.toReal_nonneg) (pmf_sum_toReal_eq_one μ)
    (fun _ _ ↦ Set.mem_univ _) (p := fun ω i ↦ ∑ t : Fin T, J ω t i)
  exact hj.trans_eq (Finset.sum_congr rfl fun ω _ ↦ smul_eq_mul _ _)

end DynamicCriteria

/-! ### 2. Finite-horizon multi-agent MDPs and occupancy measures -/

section FiniteHorizonMDP

/-- Finite-horizon multi-agent Markov decision process. -/
@[ext]
structure FiniteHorizonMDP (X U N : Type*) (T : ℕ) where
  /-- Initial state probability distribution. -/
  init : PMF X
  /-- Stage-indexed controlled state transition kernel. -/
  trans : Fin T → X → U → PMF X
  /-- Per-agent stage cost function. -/
  stageCost : N → X → U → ℝ

/-- Randomized Markovian policy `Fin T → X → PMF U`. -/
abbrev MarkovPolicy (U X : Type*) (T : ℕ) : Type _ := Fin T → X → PMF U

/-- Randomized history-dependent policy. -/
abbrev HistoryPolicy (U X : Type*) (T : ℕ) : Type _ :=
  (t : Fin T) → (Fin (t.1 + 1) → X) → (Fin t.1 → U) → PMF U

/-- Embeds a Markovian policy into a history-dependent policy via `xHist (Fin.last t.1)`. -/
def MarkovPolicy.toHistoryPolicy {U X : Type*} {T : ℕ}
    (π : MarkovPolicy U X T) : HistoryPolicy U X T :=
  fun t xHist _ ↦ π t (xHist (Fin.last t.1))

theorem markovPolicy_toHistoryPolicy_def {U X : Type*} {T : ℕ} (π : MarkovPolicy U X T) :
    π.toHistoryPolicy = fun t xHist _ ↦ π t (xHist (Fin.last t.1)) := by rfl
@[simp, grind =] lemma markovPolicy_toHistoryPolicy_apply {U X : Type*} {T : ℕ}
    (π : MarkovPolicy U X T) (t : Fin T) (xHist : Fin (t.1 + 1) → X) (uHist : Fin t.1 → U) :
    π.toHistoryPolicy t xHist uHist = π t (xHist (Fin.last t.1)) := by rfl

/-- One-step next-state distribution given a prefix trajectory `ω : Fin k → X × U`. -/
noncomputable def nextStateDist {X U N : Type*} {T : ℕ}
    (M : FiniteHorizonMDP X U N T) : (k : ℕ) → k < T → (Fin k → X × U) → PMF X
  | 0, _, _ => M.init
  | k + 1, hk, ω => M.trans ⟨k, Nat.lt_of_succ_lt hk⟩ (ω (Fin.last k)).1 (ω (Fin.last k)).2

@[simp, grind =] lemma nextStateDist_zero {X U N : Type*} {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (h0 : 0 < T) (ω : Fin 0 → X × U) :
    nextStateDist M 0 h0 ω = M.init := by rfl

@[simp, grind =] lemma nextStateDist_succ {X U N : Type*} {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (k : ℕ) (hk : k + 1 < T) (ω : Fin (k + 1) → X × U) :
    nextStateDist M (k + 1) hk ω =
      M.trans ⟨k, Nat.lt_of_succ_lt hk⟩ (ω (Fin.last k)).1 (ω (Fin.last k)).2 := by rfl

/-- Prefix trajectory distribution of length `k ≤ T` induced by `M` and `π`. -/
noncomputable def prefixTrajPMF {X U N : Type*} {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) :
    (k : ℕ) → k ≤ T → PMF (Fin k → X × U)
  | 0, _ => PMF.pure Fin.elim0
  | k + 1, hk =>
    (prefixTrajPMF M π k (Nat.le_of_succ_le hk)).bind fun ω ↦
      (nextStateDist M k hk ω).bind fun x ↦
        (π ⟨k, hk⟩ (Fin.snoc (fun j ↦ (ω j).1) x) (fun j ↦ (ω j).2)).map fun u ↦
          Fin.snoc ω (x, u)

@[simp, grind =] lemma prefixTrajPMF_zero {X U N : Type*} {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) (h0 : 0 ≤ T) :
    prefixTrajPMF M π 0 h0 = PMF.pure Fin.elim0 := by rfl

lemma prefixTrajPMF_one {X U N : Type*} {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) (h1 : 1 ≤ T) :
    prefixTrajPMF M π 1 h1 = M.init.bind fun x ↦
      (π ⟨0, h1⟩ (Fin.snoc Fin.elim0 x) Fin.elim0).map fun u ↦ Fin.snoc Fin.elim0 (x, u) := by
  simp only [prefixTrajPMF, nextStateDist, PMF.pure_bind]
  congr 1; funext x; congr 2; exact Subsingleton.elim _ _

lemma prefixTrajPMF_succ {X U N : Type*} {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) (k : ℕ) (hk : k + 1 ≤ T) :
    prefixTrajPMF M π (k + 1) hk =
      (prefixTrajPMF M π k (Nat.le_of_succ_le hk)).bind fun ω ↦
        (nextStateDist M k hk ω).bind fun x ↦
          (π ⟨k, hk⟩ (Fin.snoc (fun j ↦ (ω j).1) x) (fun j ↦ (ω j).2)).map fun u ↦
            Fin.snoc ω (x, u) := by rfl

/-- Full-horizon trajectory distribution `PMF (Fin T → X × U)` induced by `M` and `π`. -/
noncomputable def trajPMF {X U N : Type*} {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) : PMF (Fin T → X × U) :=
  prefixTrajPMF M π T le_rfl

theorem trajPMF_def {X U N : Type*} {T : ℕ} (M : FiniteHorizonMDP X U N T)
    (π : HistoryPolicy U X T) : trajPMF M π = prefixTrajPMF M π T le_rfl := by rfl

private lemma ite_congr_prop {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    (a : ℝ) (hpq : P ↔ Q) : @ite ℝ P dP a 0 = @ite ℝ Q dQ a 0 := by
  by_cases hP : P
  · exact ((@ite_eq_left_iff ℝ P dP a 0).mpr (fun hn ↦ absurd hP hn)).trans
      ((@ite_eq_left_iff ℝ Q dQ a 0).mpr (fun hn ↦ absurd (hpq.mp hP) hn)).symm
  · exact ((@ite_eq_right_iff ℝ P dP a 0).mpr (fun hp ↦ absurd hp hP)).trans
      ((@ite_eq_right_iff ℝ Q dQ a 0).mpr (fun hp ↦ absurd (hpq.mpr hp) hP)).symm

private lemma sum_pmf_bind_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    ∑ b : β, ((p.bind q) b).toReal * f b =
      ∑ a : α, (p a).toReal * ∑ b : β, (q a b).toReal * f b := by
  have h1 : ∀ b : β, ((p.bind q) b).toReal = ∑ a : α, (p a).toReal * (q a b).toReal := fun b ↦ by
    rw [PMF.bind_apply, tsum_eq_sum (s := Finset.univ) fun a ha ↦ (ha (Finset.mem_univ a)).elim,
      ENNReal.toReal_sum (fun a _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (q a) b))]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦
    (Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _).trans (Finset.mul_sum _ _ _).symm

private lemma sum_pmf_map_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (h : α → β) (f : β → ℝ) :
    ∑ b : β, ((p.map h) b).toReal * f b = ∑ a : α, (p a).toReal * f (h a) := by
  classical
  have h1 : ∀ b : β,
      ((p.map h) b).toReal = ∑ a : α, if b = h a then (p a).toReal else 0 := fun b ↦ by
    rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) fun a ha ↦ (ha (Finset.mem_univ a)).elim,
      ENNReal.toReal_sum (fun a _ ↦ by by_cases hb : b = h a <;> simp [hb, PMF.apply_ne_top])]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases hb : b = h a <;> simp [hb]
  simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ by simp

private lemma sum_prefix_step_mul {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T)
    (k : ℕ) (hk : k + 1 ≤ T) (f : (Fin (k + 1) → X × U) → ℝ) :
    ∑ ω' : Fin (k + 1) → X × U, (prefixTrajPMF M π (k + 1) hk ω').toReal * f ω' =
      ∑ ω : Fin k → X × U, (prefixTrajPMF M π k (Nat.le_of_succ_le hk) ω).toReal *
        ∑ x : X, (nextStateDist M k hk ω x).toReal *
          ∑ u : U, (π ⟨k, hk⟩ (Fin.snoc (fun j ↦ (ω j).1) x) (fun j ↦ (ω j).2) u).toReal *
            f (Fin.snoc ω (x, u)) := by
  rw [prefixTrajPMF_succ, sum_pmf_bind_toReal_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ congrArg _ ?_
  rw [sum_pmf_bind_toReal_mul]
  exact Finset.sum_congr rfl fun x _ ↦ congrArg _ (sum_pmf_map_toReal_mul _ _ _)

private lemma sum_pair_ite_mul {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (w : ι → ℝ) (a₀ : ι → α) (b₀ : ι → β) (g : α → β → ℝ) :
    ∑ x : α, ∑ y : β, g x y * (∑ i : ι, if a₀ i = x ∧ b₀ i = y then w i else 0) =
      ∑ i : ι, w i * g (a₀ i) (b₀ i) := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset ι))]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  have h1 : ∀ x : α, (∑ y : β, g x y * (if a₀ i = x ∧ b₀ i = y then w i else 0)) =
      if a₀ i = x then w i * g x (b₀ i) else 0 := fun x ↦ by
    by_cases hx : a₀ i = x
    · subst hx; simp only [true_and, mul_ite, mul_zero, mul_comm]
      exact Finset.sum_ite_eq_of_mem Finset.univ (b₀ i) (fun x ↦ w i * g (a₀ i) x)
        (Finset.mem_univ _)
    · simp only [hx, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [h1]
  exact Finset.sum_ite_eq_of_mem Finset.univ (a₀ i) (fun x ↦ w i * g x (b₀ i)) (Finset.mem_univ _)

private lemma sum_prefixTrajPMF_restrict {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) :
    ∀ {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ T) (g : (Fin k → X × U) → ℝ),
      ∑ ω : Fin m → X × U,
        (prefixTrajPMF M π m hm ω).toReal * g (fun j ↦ ω (Fin.castLE hkm j)) =
      ∑ ω₀ : Fin k → X × U,
        (prefixTrajPMF M π k (le_trans hkm hm) ω₀).toReal * g ω₀
  | k, 0, hkm, hm, g => by
    have hk0 : k = 0 := Nat.le_zero.mp hkm; subst hk0
    exact Finset.sum_congr rfl fun ω _ ↦ congrArg _ (congrArg g (Subsingleton.elim _ _))
  | k, m + 1, hkm, hm, g => by
    rcases eq_or_lt_of_le hkm with rfl | hklt
    · exact Finset.sum_congr rfl fun ω _ ↦ rfl
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hklt
      have hm' : m ≤ T := Nat.le_of_succ_le hm
      rw [sum_prefix_step_mul]
      have hinner : ∀ ω : Fin m → X × U,
          (∑ x : X, (nextStateDist M m hm ω x).toReal *
            ∑ u : U, (π ⟨m, hm⟩ (Fin.snoc (fun j ↦ (ω j).1) x) (fun j ↦ (ω j).2) u).toReal *
              g (fun j ↦ (Fin.snoc (α := fun _ ↦ X × U) ω (x, u)) (Fin.castLE hkm j))) =
          g (fun j ↦ ω (Fin.castLE hkm' j)) := fun ω ↦ by
        have hcast : ∀ (x : X) (u : U),
            (fun j : Fin k ↦ (Fin.snoc (α := fun _ ↦ X × U) ω (x, u)) (Fin.castLE hkm j)) =
              fun j : Fin k ↦ ω (Fin.castLE hkm' j) := fun x u ↦ funext fun j ↦ by
          have hidx : Fin.castLE hkm j = (Fin.castLE hkm' j).castSucc := Fin.ext rfl
          rw [hidx]
          exact Fin.snoc_castSucc (α := fun _ ↦ X × U) (x, u) ω (Fin.castLE hkm' j)
        simp_rw [hcast, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
        rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
      simp_rw [hinner]
      exact sum_prefixTrajPMF_restrict M π hkm' hm' g

private lemma sum_trajPMF_prefix_ite {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T)
    (t : Fin T) (P : (Fin (t.1 + 1) → X × U) → Prop) [DecidablePred P] :
    (∑ ω : Fin T → X × U,
      if P (fun j : Fin (t.1 + 1) ↦ ω (Fin.castLE t.2 j))
        then (trajPMF M π ω).toReal else 0) =
      ∑ ω : Fin (t.1 + 1) → X × U,
        if P ω then (prefixTrajPMF M π (t.1 + 1) t.2 ω).toReal else 0 := by
  rw [trajPMF_def]
  have hrew : (∑ ω : Fin T → X × U,
      if P (fun j : Fin (t.1 + 1) ↦ ω (Fin.castLE t.2 j))
        then (prefixTrajPMF M π T le_rfl ω).toReal else 0) =
      ∑ ω : Fin T → X × U,
        (prefixTrajPMF M π T le_rfl ω).toReal *
          (if P (fun j : Fin (t.1 + 1) ↦ ω (Fin.castLE t.2 j)) then 1 else 0) :=
    Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
  refine hrew.trans ((sum_prefixTrajPMF_restrict M π t.2 le_rfl
    (fun ω' ↦ if P ω' then 1 else 0)).trans (Finset.sum_congr rfl fun ω _ ↦ ?_))
  by_cases h : P ω <;> simp [h]

/-- Stage-wise state-action occupancy measure `σ_t(x, u) = ℙ^{M, π}(X_t = x, U_t = u)`. -/
noncomputable def occupancyMeasure {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T)
    (t : Fin T) (x : X) (u : U) : ℝ :=
  ∑ ω : Fin T → X × U,
    @ite ℝ ((ω t).1 = x ∧ (ω t).2 = u) (Classical.propDecidable _) (trajPMF M π ω).toReal 0

theorem occupancyMeasure_def {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) (t : Fin T) (x : X) (u : U) :
    occupancyMeasure M π t x u =
      ∑ ω : Fin T → X × U,
        @ite ℝ ((ω t).1 = x ∧ (ω t).2 = u) (Classical.propDecidable _)
          (trajPMF M π ω).toReal 0 := by rfl

@[simp, grind =] lemma occupancyMeasure_apply {X U N : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] [DecidableEq U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) (t : Fin T) (x : X) (u : U) :
    occupancyMeasure M π t x u =
      ∑ ω : Fin T → X × U, if (ω t).1 = x ∧ (ω t).2 = u then (trajPMF M π ω).toReal else 0 := by
  rw [occupancyMeasure_def]; congr! 2

private lemma occupancyMeasure_eq_prefix {X U N : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] [DecidableEq U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) (t : Fin T) (x : X) (u : U) :
    occupancyMeasure M π t x u =
      ∑ ω : Fin (t.1 + 1) → X × U,
        if (ω (Fin.last t.1)).1 = x ∧ (ω (Fin.last t.1)).2 = u
          then (prefixTrajPMF M π (t.1 + 1) t.2 ω).toReal else 0 := by
  rw [occupancyMeasure_apply]
  have hcast : ∀ ω : Fin T → X × U,
      (fun j : Fin (t.1 + 1) ↦ ω (Fin.castLE t.2 j)) (Fin.last t.1) = ω t :=
    fun ω ↦ congrArg ω (Fin.ext rfl)
  simp_rw [← hcast]
  exact sum_trajPMF_prefix_ite M π t
    (fun ω' ↦ (ω' (Fin.last t.1)).1 = x ∧ (ω' (Fin.last t.1)).2 = u)

/-- Feasibility predicate for stage-wise state-action occupancy measures on `M`. -/
def IsFeasibleOccupancy {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (σ : Fin T → X → U → ℝ) : Prop :=
  (∀ t x u, 0 ≤ σ t x u) ∧
    (∀ (h0 : 0 < T) (x : X), ∑ u : U, σ ⟨0, h0⟩ x u = (M.init x).toReal) ∧
    (∀ (t : ℕ) (ht : t + 1 < T) (x : X),
      ∑ u : U, σ ⟨t + 1, ht⟩ x u =
        ∑ x' : X, ∑ u' : U,
          (M.trans ⟨t, Nat.lt_of_succ_lt ht⟩ x' u' x).toReal *
            σ ⟨t, Nat.lt_of_succ_lt ht⟩ x' u')

theorem isFeasibleOccupancy_def {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (σ : Fin T → X → U → ℝ) :
    IsFeasibleOccupancy M σ =
      ((∀ t x u, 0 ≤ σ t x u) ∧
        (∀ (h0 : 0 < T) (x : X), ∑ u : U, σ ⟨0, h0⟩ x u = (M.init x).toReal) ∧
        (∀ (t : ℕ) (ht : t + 1 < T) (x : X),
          ∑ u : U, σ ⟨t + 1, ht⟩ x u =
            ∑ x' : X, ∑ u' : U,
              (M.trans ⟨t, Nat.lt_of_succ_lt ht⟩ x' u' x).toReal *
                σ ⟨t, Nat.lt_of_succ_lt ht⟩ x' u')) := by rfl
@[grind =] lemma isFeasibleOccupancy_iff {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (σ : Fin T → X → U → ℝ) :
    IsFeasibleOccupancy M σ ↔
      (∀ t x u, 0 ≤ σ t x u) ∧
        (∀ (h0 : 0 < T) (x : X), ∑ u : U, σ ⟨0, h0⟩ x u = (M.init x).toReal) ∧
        (∀ (t : ℕ) (ht : t + 1 < T) (x : X),
          ∑ u : U, σ ⟨t + 1, ht⟩ x u =
            ∑ x' : X, ∑ u' : U,
              (M.trans ⟨t, Nat.lt_of_succ_lt ht⟩ x' u' x).toReal *
                σ ⟨t, Nat.lt_of_succ_lt ht⟩ x' u') := by rfl

/-- Nonnegativity of a feasible occupancy measure. -/
theorem IsFeasibleOccupancy.nonneg {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    {M : FiniteHorizonMDP X U N T} {σ : Fin T → X → U → ℝ}
    (hσ : IsFeasibleOccupancy M σ) (t : Fin T) (x : X) (u : U) : 0 ≤ σ t x u := hσ.1 t x u

/-- Initial-stage marginal identity for a feasible occupancy measure. -/
theorem IsFeasibleOccupancy.init_eq {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    {M : FiniteHorizonMDP X U N T} {σ : Fin T → X → U → ℝ}
    (hσ : IsFeasibleOccupancy M σ) (h0 : 0 < T) (x : X) :
    ∑ u : U, σ ⟨0, h0⟩ x u = (M.init x).toReal := hσ.2.1 h0 x

/-- Chapman–Kolmogorov transition identity for a feasible occupancy measure. -/
theorem IsFeasibleOccupancy.trans_eq {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    {M : FiniteHorizonMDP X U N T} {σ : Fin T → X → U → ℝ}
    (hσ : IsFeasibleOccupancy M σ) (t : ℕ) (ht : t + 1 < T) (x : X) :
    ∑ u : U, σ ⟨t + 1, ht⟩ x u =
      ∑ x' : X, ∑ u' : U,
        (M.trans ⟨t, Nat.lt_of_succ_lt ht⟩ x' u' x).toReal *
          σ ⟨t, Nat.lt_of_succ_lt ht⟩ x' u' := hσ.2.2 t ht x

/-- Total mass of a feasible occupancy measure at every stage `t : Fin T` equals `1`. -/
theorem IsFeasibleOccupancy.sum_eq_one {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    {M : FiniteHorizonMDP X U N T} {σ : Fin T → X → U → ℝ}
    (hσ : IsFeasibleOccupancy M σ) (t : Fin T) :
    ∑ x : X, ∑ u : U, σ t x u = 1 := by
  rcases t with ⟨k, hk⟩
  induction k with
  | zero => simp_rw [hσ.init_eq hk]; exact pmf_sum_toReal_eq_one M.init
  | succ k ih =>
    have hk' : k < T := Nat.lt_of_succ_lt hk
    simp_rw [hσ.trans_eq k hk]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset U))]
    have hterm : ∀ x' u', (∑ x : X, (M.trans ⟨k, hk'⟩ x' u' x).toReal * σ ⟨k, hk'⟩ x' u') =
        σ ⟨k, hk'⟩ x' u' := fun x' u' ↦ by
      rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
    simp_rw [hterm]; rw [Finset.sum_comm]; exact ih hk'

private lemma sum_occupancyMeasure_u {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) (t : Fin T) (x : X) :
    ∑ u : U, occupancyMeasure M π t x u =
      ∑ ω : Fin t.1 → X × U,
        (prefixTrajPMF M π t.1 (Nat.le_of_succ_le t.2) ω).toReal *
          (nextStateDist M t.1 t.2 ω x).toReal := by
  classical
  simp_rw [occupancyMeasure_eq_prefix]; rw [Finset.sum_comm]
  have hcollapse : ∀ ω' : Fin (t.1 + 1) → X × U,
      (∑ u : U, if (ω' (Fin.last t.1)).1 = x ∧ (ω' (Fin.last t.1)).2 = u
        then (prefixTrajPMF M π (t.1 + 1) t.2 ω').toReal else 0) =
      (prefixTrajPMF M π (t.1 + 1) t.2 ω').toReal *
        (if (ω' (Fin.last t.1)).1 = x then 1 else 0) := fun ω' ↦ by
    by_cases hx : (ω' (Fin.last t.1)).1 = x <;> simp [hx]
  simp_rw [hcollapse, sum_prefix_step_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hstep : ∀ x' : X,
      (∑ u : U,
        (π t (Fin.snoc (fun j ↦ (ω j).1) x') (fun j ↦ (ω j).2) u).toReal *
          (if (Fin.snoc (α := fun _ ↦ X × U) ω (x', u) (Fin.last t.1)).1 = x then 1 else 0)) =
      (if x' = x then 1 else 0) := fun x' ↦ by
    have hlast : ∀ u : U, (Fin.snoc (α := fun _ ↦ X × U) ω (x', u) (Fin.last t.1)).1 = x' :=
      fun u ↦ congrArg Prod.fst (Fin.snoc_last (α := fun _ ↦ X × U) (x', u) ω)
    simp_rw [hlast, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
  simp_rw [hstep]; simp

/-- Every history-dependent policy `π` induces a feasible occupancy measure on `M`. -/
theorem occupancyMeasure_isFeasible_history {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) :
    IsFeasibleOccupancy M (occupancyMeasure M π) := by
  classical
  refine ⟨fun t x u ↦ ?_, fun h0 x ↦ ?_, fun t ht x ↦ ?_⟩
  · rw [occupancyMeasure_apply]
    exact Finset.sum_nonneg fun ω _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  · rw [sum_occupancyMeasure_u]
    have hdef : (default : Fin 0 → X × U) = Fin.elim0 := Subsingleton.elim _ _
    simp [nextStateDist, hdef]
  · rw [sum_occupancyMeasure_u]; simp only [nextStateDist]
    have ht' : t < T := Nat.lt_of_succ_lt ht
    simp_rw [occupancyMeasure_eq_prefix M π ⟨t, ht'⟩]
    exact (sum_pair_ite_mul
      (fun ω : Fin (t + 1) → X × U ↦ (prefixTrajPMF M π (t + 1) ht.le ω).toReal)
      (fun ω ↦ (ω (Fin.last t)).1) (fun ω ↦ (ω (Fin.last t)).2)
      (fun x' u' ↦ (M.trans ⟨t, ht'⟩ x' u' x).toReal)).symm

/-- Every Markovian policy `π` induces a feasible occupancy measure on `M`. -/
theorem occupancyMeasure_isFeasible {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : MarkovPolicy U X T) :
    IsFeasibleOccupancy M (occupancyMeasure M π.toHistoryPolicy) :=
  occupancyMeasure_isFeasible_history M π.toHistoryPolicy

/-- Normalization identity for `reconstructPolicy`. -/
lemma reconstructPolicy_sum_eq_one {X U : Type*} [Fintype U] [Nonempty U] {T : ℕ}
    (σ : Fin T → X → U → ℝ) (t : Fin T) (x : X) :
    ∑ u : U,
      (if (∀ u', 0 ≤ σ t x u') ∧ 0 < ∑ u', σ t x u'
        then ENNReal.ofReal (σ t x u / ∑ u', σ t x u')
        else ENNReal.ofReal (1 / (Fintype.card U : ℝ))) = 1 := by
  by_cases h : (∀ u', 0 ≤ σ t x u') ∧ 0 < ∑ u', σ t x u'
  · simp_rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    have hnonneg : ∀ u ∈ (Finset.univ : Finset U), 0 ≤ σ t x u / ∑ u', σ t x u' :=
      fun u _ ↦ div_nonneg (h.1 u) h.2.le
    rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, ← Finset.sum_div, div_self h.2.ne',
      ENNReal.ofReal_one]
  · simp_rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_one_div_cancel hcard, ENNReal.ofReal_one]

/-- Reconstructs a randomized Markovian policy from a state-action occupancy measure `σ`. -/
noncomputable def reconstructPolicy {X U : Type*} [Fintype U] [Nonempty U] {T : ℕ}
    (σ : Fin T → X → U → ℝ) : MarkovPolicy U X T :=
  fun t x ↦ PMF.ofFintype
    (fun u ↦
      if (∀ u', 0 ≤ σ t x u') ∧ 0 < ∑ u', σ t x u'
        then ENNReal.ofReal (σ t x u / ∑ u', σ t x u')
        else ENNReal.ofReal (1 / (Fintype.card U : ℝ)))
    (reconstructPolicy_sum_eq_one σ t x)

theorem reconstructPolicy_def {X U : Type*} [Fintype U] [Nonempty U] {T : ℕ}
    (σ : Fin T → X → U → ℝ) :
    reconstructPolicy σ = fun t x ↦ PMF.ofFintype
      (fun u ↦
        if (∀ u', 0 ≤ σ t x u') ∧ 0 < ∑ u', σ t x u'
          then ENNReal.ofReal (σ t x u / ∑ u', σ t x u')
          else ENNReal.ofReal (1 / (Fintype.card U : ℝ)))
      (reconstructPolicy_sum_eq_one σ t x) := by rfl
lemma reconstructPolicy_apply {X U : Type*} [Fintype U] [Nonempty U] {T : ℕ}
    (σ : Fin T → X → U → ℝ) (t : Fin T) (x : X) (u : U) :
    reconstructPolicy σ t x u =
      if (∀ u', 0 ≤ σ t x u') ∧ 0 < ∑ u', σ t x u'
        then ENNReal.ofReal (σ t x u / ∑ u', σ t x u')
        else ENNReal.ofReal (1 / (Fintype.card U : ℝ)) := by exact PMF.ofFintype_apply _ u
lemma reconstructPolicy_toReal_of_pos {X U : Type*} [Fintype U] [Nonempty U] {T : ℕ}
    {σ : Fin T → X → U → ℝ} {t : Fin T} {x : X}
    (hnonneg : ∀ u', 0 ≤ σ t x u') (hpos : 0 < ∑ u', σ t x u') (u : U) :
    (reconstructPolicy σ t x u).toReal = σ t x u / ∑ u', σ t x u' := by
  have hboth : (∀ u', 0 ≤ σ t x u') ∧ 0 < ∑ u', σ t x u' := ⟨hnonneg, hpos⟩
  rw [reconstructPolicy_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hboth hn),
    ENNReal.toReal_ofReal (div_nonneg (hnonneg u) hpos.le)]

private lemma occupancyMeasure_markov_apply {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : MarkovPolicy U X T) :
    (∀ (h0 : 0 < T) (x : X) (u : U),
      occupancyMeasure M π.toHistoryPolicy ⟨0, h0⟩ x u =
        (M.init x).toReal * (π ⟨0, h0⟩ x u).toReal) ∧
    (∀ (t : ℕ) (ht : t + 1 < T) (x : X) (u : U),
      occupancyMeasure M π.toHistoryPolicy ⟨t + 1, ht⟩ x u =
        (∑ x' : X, ∑ u' : U,
          (M.trans ⟨t, Nat.lt_of_succ_lt ht⟩ x' u' x).toReal *
            occupancyMeasure M π.toHistoryPolicy ⟨t, Nat.lt_of_succ_lt ht⟩ x' u') *
          (π ⟨t + 1, ht⟩ x u).toReal) := by
  classical
  have hstep_gen : ∀ (k : ℕ) (hk : k + 1 ≤ T) (x : X) (u : U),
      occupancyMeasure M π.toHistoryPolicy ⟨k, hk⟩ x u =
        (∑ ω : Fin k → X × U,
          (prefixTrajPMF M π.toHistoryPolicy k (Nat.le_of_succ_le hk) ω).toReal *
            (nextStateDist M k hk ω x).toReal) *
          (π ⟨k, hk⟩ x u).toReal := fun k hk x u ↦ by
    rw [occupancyMeasure_eq_prefix]
    have hrew : (∑ ω : Fin (k + 1) → X × U,
        if (ω (Fin.last k)).1 = x ∧ (ω (Fin.last k)).2 = u
          then (prefixTrajPMF M π.toHistoryPolicy (k + 1) hk ω).toReal else 0) =
        ∑ ω : Fin (k + 1) → X × U,
          (prefixTrajPMF M π.toHistoryPolicy (k + 1) hk ω).toReal *
            (if (ω (Fin.last k)).1 = x ∧ (ω (Fin.last k)).2 = u then 1 else 0) :=
      Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
    rw [hrew, sum_prefix_step_mul]
    simp_rw [markovPolicy_toHistoryPolicy_apply, Fin.snoc_last]
    have hxu : ∀ x' : X,
        (∑ u' : U, (π ⟨k, hk⟩ x' u').toReal * (if x' = x ∧ u' = u then (1 : ℝ) else 0)) =
        if x' = x then (π ⟨k, hk⟩ x u).toReal else 0 := fun x' ↦ by
      by_cases hx' : x' = x <;> simp [hx']
    simp_rw [hxu]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← mul_assoc,
      ← Finset.sum_mul]
  refine ⟨fun h0 x u ↦ ?_, fun t ht x u ↦ ?_⟩
  · rw [hstep_gen 0 h0 x u]
    have hdef : (default : Fin 0 → X × U) = Fin.elim0 := Subsingleton.elim _ _
    simp [nextStateDist, hdef]
  · have ht' : t < T := Nat.lt_of_succ_lt ht
    rw [hstep_gen (t + 1) ht x u]; congr 1; simp only [nextStateDist]
    simp_rw [occupancyMeasure_eq_prefix M π.toHistoryPolicy ⟨t, ht'⟩]
    exact (sum_pair_ite_mul
      (fun ω : Fin (t + 1) → X × U ↦ (prefixTrajPMF M π.toHistoryPolicy (t + 1) ht.le ω).toReal)
      (fun ω ↦ (ω (Fin.last t)).1) (fun ω ↦ (ω (Fin.last t)).2)
      (fun x' u' ↦ (M.trans ⟨t, ht'⟩ x' u' x).toReal)).symm

private lemma scale_reconstruct_eq {U : Type*} [Fintype U]
    {σ_xu : U → ℝ} (hnonneg : ∀ u', 0 ≤ σ_xu u') {mass : ℝ} (hmass : ∑ u' : U, σ_xu u' = mass)
    {p : U → ℝ} (hp : ∀ _ : 0 < ∑ u', σ_xu u', ∀ u, p u = σ_xu u / ∑ u', σ_xu u')
    (u : U) : mass * p u = σ_xu u := by
  rw [← hmass]; set S : ℝ := ∑ u' : U, σ_xu u'
  by_cases hS : S = 0
  · rw [hS, zero_mul, (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ ↦ hnonneg u')).mp
      hS u (Finset.mem_univ u)]
  · rw [hp (lt_of_le_of_ne (Finset.sum_nonneg fun u' _ ↦ hnonneg u') (Ne.symm hS)) u,
      mul_div_cancel₀ _ hS]

/-- Occupancy-measure realization theorem: for any feasible occupancy measure `σ` on `M`,
the reconstructed Markovian policy `reconstructPolicy σ` induces occupancy measure `σ`. -/
theorem occupancyMeasure_reconstructPolicy_eq {X U N : Type*}
    [Fintype X] [Fintype U] [Nonempty U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) {σ : Fin T → X → U → ℝ} (hσ : IsFeasibleOccupancy M σ) :
    occupancyMeasure M (reconstructPolicy σ).toHistoryPolicy = σ := by
  classical
  ext t x u; rcases t with ⟨k, hk⟩
  induction k generalizing x u with
  | zero =>
    rw [(occupancyMeasure_markov_apply M (reconstructPolicy σ)).1 hk x u]
    exact scale_reconstruct_eq (fun u' ↦ hσ.nonneg ⟨0, hk⟩ x u') (hσ.init_eq hk x)
      (fun hpos u' ↦ reconstructPolicy_toReal_of_pos (fun u'' ↦ hσ.nonneg ⟨0, hk⟩ x u'') hpos u') u
  | succ k ih =>
    have hk' : k < T := Nat.lt_of_succ_lt hk
    rw [(occupancyMeasure_markov_apply M (reconstructPolicy σ)).2 k hk x u,
      (Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun u' _ ↦ by
        rw [ih x' u' hk']).trans (hσ.trans_eq k hk x).symm]
    exact scale_reconstruct_eq (fun u' ↦ hσ.nonneg ⟨k + 1, hk⟩ x u') rfl
      (fun hpos u' ↦
        reconstructPolicy_toReal_of_pos (fun u'' ↦ hσ.nonneg ⟨k + 1, hk⟩ x u'') hpos u') u

/-- Stage-wise expectation identity relating `trajPMF M π` to `occupancyMeasure M π`. -/
theorem sum_trajPMF_stage_eq_occupancy {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) (t : Fin T) (g : X → U → ℝ) :
    ∑ ω : Fin T → X × U, (trajPMF M π ω).toReal * g (ω t).1 (ω t).2 =
      ∑ x : X, ∑ u : U, occupancyMeasure M π t x u * g x u := by
  classical
  simp_rw [occupancyMeasure_apply]
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ mul_comm _ _]
  exact (sum_pair_ite_mul (fun ω ↦ (trajPMF M π ω).toReal)
    (fun ω ↦ (ω t).1) (fun ω ↦ (ω t).2) g).symm

/-- Occupancy-measure linear program reduction for `SEC` dynamic welfare. -/
theorem secWelfare_eq_occupancy_sum {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) (C : (N → ℝ) → ℝ) :
    secWelfare C (trajPMF M π) (fun ω t i ↦ M.stageCost i (ω t).1 (ω t).2) =
      ∑ t : Fin T, ∑ x : X, ∑ u : U, occupancyMeasure M π t x u * C (fun i ↦ M.stageCost i x u) :=
  Finset.sum_congr rfl fun t _ ↦
    sum_trajPMF_stage_eq_occupancy M π t (fun x u ↦ C (fun i ↦ M.stageCost i x u))

/-- Occupancy-measure reduction for `SCE` dynamic welfare. -/
theorem sceWelfare_eq_occupancy_sum {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) (C : (N → ℝ) → ℝ) :
    sceWelfare C (trajPMF M π) (fun ω t i ↦ M.stageCost i (ω t).1 (ω t).2) =
      ∑ t : Fin T, C (fun i ↦ ∑ x : X, ∑ u : U, occupancyMeasure M π t x u * M.stageCost i x u) :=
  Finset.sum_congr rfl fun t _ ↦
    congrArg C (funext fun i ↦ sum_trajPMF_stage_eq_occupancy M π t (M.stageCost i))

/-- Occupancy-measure reduction for `CES` dynamic welfare. -/
theorem cesWelfare_eq_occupancy_sum {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) (C : (N → ℝ) → ℝ) :
    cesWelfare C (trajPMF M π) (fun ω t i ↦ M.stageCost i (ω t).1 (ω t).2) =
      C (fun i ↦ ∑ t : Fin T, ∑ x : X, ∑ u : U,
        occupancyMeasure M π t x u * M.stageCost i x u) := by
  rw [cesWelfare_apply]; refine congrArg C (funext fun i ↦ ?_)
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ sum_trajPMF_stage_eq_occupancy M π t (M.stageCost i)

/-! #### Cumulative-cost state augmentation for `ECS` dynamic welfare -/

/-- State-augmented MDP on `X × (N → ℝ)` tracking cumulative per-agent stage costs `z : N → ℝ`. -/
noncomputable def augmentedMDP {X U N : Type*} {T : ℕ}
    (M : FiniteHorizonMDP X U N T) : FiniteHorizonMDP (X × (N → ℝ)) U N T where
  init := M.init.map (fun x ↦ (x, 0))
  trans t xz u := (M.trans t xz.1 u).map (fun x' ↦ (x', fun i ↦ xz.2 i + M.stageCost i xz.1 u))
  stageCost i xz u := xz.2 i + M.stageCost i xz.1 u

@[simp, grind =] lemma augmentedMDP_init {X U N : Type*} {T : ℕ} (M : FiniteHorizonMDP X U N T) :
    (augmentedMDP M).init = M.init.map (fun x ↦ (x, 0)) := by rfl
@[simp, grind =] lemma augmentedMDP_trans {X U N : Type*} {T : ℕ} (M : FiniteHorizonMDP X U N T)
    (t : Fin T) (xz : X × (N → ℝ)) (u : U) : (augmentedMDP M).trans t xz u =
      (M.trans t xz.1 u).map (fun x' ↦ (x', fun i ↦ xz.2 i + M.stageCost i xz.1 u)) := by rfl
@[simp, grind =] lemma augmentedMDP_stageCost {X U N : Type*} {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (i : N) (xz : X × (N → ℝ)) (u : U) :
    (augmentedMDP M).stageCost i xz u = xz.2 i + M.stageCost i xz.1 u := by rfl

/-- Lifts a history-dependent policy `π : HistoryPolicy U X T` to
`HistoryPolicy U (X × (N → ℝ)) T`. -/
def augmentPolicy {X U N : Type*} {T : ℕ} (π : HistoryPolicy U X T) :
    HistoryPolicy U (X × (N → ℝ)) T :=
  fun t xzHist uHist ↦ π t (fun j ↦ (xzHist j).1) uHist

theorem augmentPolicy_def {X U : Type*} (N : Type*) {T : ℕ} (π : HistoryPolicy U X T) :
    augmentPolicy (N := N) π = fun t xzHist uHist ↦ π t (fun j ↦ (xzHist j).1) uHist := by rfl
@[simp, grind =] lemma augmentPolicy_apply {X U N : Type*} {T : ℕ} (π : HistoryPolicy U X T)
    (t : Fin T) (xzHist : Fin (t.1 + 1) → X × (N → ℝ)) (uHist : Fin t.1 → U) :
    augmentPolicy π t xzHist uHist = π t (fun j ↦ (xzHist j).1) uHist := by rfl

/-- Deterministic cumulative-cost lift of a prefix trajectory `ω : Fin k → X × U`. -/
def augmentTraj {X U N : Type*} {T : ℕ} (M : FiniteHorizonMDP X U N T)
    (k : ℕ) (ω : Fin k → X × U) (s : Fin k) : (X × (N → ℝ)) × U :=
  (((ω s).1, fun i ↦ ∑ r : Fin s.1,
      M.stageCost i (ω ⟨r.1, lt_trans r.2 s.2⟩).1 (ω ⟨r.1, lt_trans r.2 s.2⟩).2), (ω s).2)

theorem augmentTraj_def {X U N : Type*} {T : ℕ} (M : FiniteHorizonMDP X U N T)
    (k : ℕ) (ω : Fin k → X × U) :
    augmentTraj M k ω = fun s ↦ (((ω s).1, fun i ↦ ∑ r : Fin s.1,
      M.stageCost i (ω ⟨r.1, lt_trans r.2 s.2⟩).1 (ω ⟨r.1, lt_trans r.2 s.2⟩).2), (ω s).2) := by
  rfl
@[simp, grind =] lemma augmentTraj_apply {X U N : Type*} {T : ℕ} (M : FiniteHorizonMDP X U N T)
    (k : ℕ) (ω : Fin k → X × U) (s : Fin k) :
    augmentTraj M k ω s = (((ω s).1, fun i ↦ ∑ r : Fin s.1,
      M.stageCost i (ω ⟨r.1, lt_trans r.2 s.2⟩).1 (ω ⟨r.1, lt_trans r.2 s.2⟩).2), (ω s).2) := by
  rfl

/-- Injectivity of cumulative-cost trajectory lifting `augmentTraj M k`. -/
theorem augmentTraj_injective {X U N : Type*} {T : ℕ} (M : FiniteHorizonMDP X U N T)
    (k : ℕ) : Function.Injective (augmentTraj M k) := fun _ _ h ↦
  funext fun s ↦ Prod.ext (congrArg (fun Ω ↦ (Ω s).1.1) h) (congrArg (fun Ω ↦ (Ω s).2) h)

private lemma augmentTraj_snoc {X U N : Type*} {T : ℕ} (M : FiniteHorizonMDP X U N T)
    (k : ℕ) (ω : Fin k → X × U) (x : X) (u : U) :
    augmentTraj M (k + 1) (Fin.snoc ω (x, u)) =
      Fin.snoc (augmentTraj M k ω)
        ((x, fun i ↦ ∑ r : Fin k, M.stageCost i (ω r).1 (ω r).2), u) := by
  funext s; refine Fin.lastCases ?_ (fun j ↦ ?_) s
  · rw [Fin.snoc_last]; refine Prod.ext (Prod.ext (by simp) (funext fun i ↦ ?_)) (by simp)
    simp only [augmentTraj_apply, Fin.snoc_last]
    exact Finset.sum_congr rfl fun r _ ↦ by
      have hp := Fin.snoc_castSucc (α := fun _ ↦ X × U) (x, u) ω r
      exact congrArg (fun p : X × U ↦ M.stageCost i p.1 p.2) hp
  · rw [Fin.snoc_castSucc]; refine Prod.ext (Prod.ext (by simp) (funext fun i ↦ ?_)) (by simp)
    simp only [augmentTraj_apply, Fin.snoc_castSucc]
    exact Finset.sum_congr rfl fun r _ ↦ by
      have hp := Fin.snoc_castSucc (α := fun _ ↦ X × U) (x, u) ω ⟨r.1, lt_trans r.2 j.2⟩
      exact congrArg (fun p : X × U ↦ M.stageCost i p.1 p.2) hp

/-- Projects a Markovian policy on `X × (N → ℝ)` down to a history-dependent policy on `X`. -/
def deaugmentPolicy {X U N : Type*} {T : ℕ} (M : FiniteHorizonMDP X U N T)
    (π_aug : MarkovPolicy U (X × (N → ℝ)) T) : HistoryPolicy U X T :=
  fun t xHist uHist ↦ π_aug t
    (xHist (Fin.last t.1), fun i ↦ ∑ s : Fin t.1, M.stageCost i (xHist s.castSucc) (uHist s))

theorem deaugmentPolicy_def {X U N : Type*} {T : ℕ} (M : FiniteHorizonMDP X U N T)
    (π_aug : MarkovPolicy U (X × (N → ℝ)) T) :
    deaugmentPolicy M π_aug = fun t xHist uHist ↦ π_aug t
      (xHist (Fin.last t.1),
        fun i ↦ ∑ s : Fin t.1, M.stageCost i (xHist s.castSucc) (uHist s)) := by rfl
@[simp, grind =] lemma deaugmentPolicy_apply {X U N : Type*} {T : ℕ} (M : FiniteHorizonMDP X U N T)
    (π_aug : MarkovPolicy U (X × (N → ℝ)) T) (t : Fin T)
    (xHist : Fin (t.1 + 1) → X) (uHist : Fin t.1 → U) :
    deaugmentPolicy M π_aug t xHist uHist = π_aug t
      (xHist (Fin.last t.1),
        fun i ↦ ∑ s : Fin t.1, M.stageCost i (xHist s.castSucc) (uHist s)) := by rfl

private lemma nextStateDist_augmentTraj {X U N : Type*} {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (k : ℕ) (hk : k < T) (ω : Fin k → X × U) :
    nextStateDist (augmentedMDP M) k hk (augmentTraj M k ω) =
      (nextStateDist M k hk ω).map
        (fun x ↦ (x, fun i ↦ ∑ r : Fin k, M.stageCost i (ω r).1 (ω r).2)) := by
  cases k with
  | zero => simp only [nextStateDist]; rfl
  | succ k' =>
    simp only [nextStateDist, augmentedMDP_trans, augmentTraj_apply]
    congr 1; funext x'; congr 1; funext i; rw [Fin.sum_univ_castSucc]; rfl

private lemma prefixTrajPMF_augmented_eq_map {X U N : Type*} {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π_aug : HistoryPolicy U (X × (N → ℝ)) T)
    (π : HistoryPolicy U X T)
    (hagree : ∀ (t : Fin T) (ω : Fin t.1 → X × U) (x : X),
      π_aug t
        (Fin.snoc (fun j ↦ (augmentTraj M t.1 ω j).1)
          (x, fun i ↦ ∑ r : Fin t.1, M.stageCost i (ω r).1 (ω r).2))
        (fun j ↦ (augmentTraj M t.1 ω j).2) =
      π t (Fin.snoc (fun j ↦ (ω j).1) x) (fun j ↦ (ω j).2)) :
    ∀ (k : ℕ) (hk : k ≤ T),
      prefixTrajPMF (augmentedMDP M) π_aug k hk =
        (prefixTrajPMF M π k hk).map (augmentTraj M k)
  | 0, hk => by
    rw [prefixTrajPMF_zero, prefixTrajPMF_zero, PMF.pure_map]
    exact congrArg PMF.pure (Subsingleton.elim _ _)
  | k + 1, hk => by
    have hk' : k ≤ T := Nat.le_of_succ_le hk
    rw [prefixTrajPMF_succ, prefixTrajPMF_succ,
      prefixTrajPMF_augmented_eq_map M π_aug π hagree k hk', PMF.map_bind, PMF.bind_map]
    congr 1; funext ω; dsimp only [Function.comp_apply]
    rw [nextStateDist_augmentTraj, PMF.map_bind, PMF.bind_map]
    congr 1; funext x; dsimp only [Function.comp_apply]
    rw [hagree ⟨k, hk⟩ ω x, PMF.map_comp]
    congr 1; funext u; exact (augmentTraj_snoc M k ω x u).symm

/-- Pushforward identity for `trajPMF (augmentedMDP M) (augmentPolicy π)`. -/
theorem trajPMF_augmented_eq_map {X U N : Type*} {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) :
    trajPMF (augmentedMDP M) (augmentPolicy π) = (trajPMF M π).map (augmentTraj M T) := by
  refine prefixTrajPMF_augmented_eq_map M (augmentPolicy π) π (fun t ω x ↦ ?_) T le_rfl
  rw [augmentPolicy_apply]; congr 1; ext j; refine Fin.lastCases ?_ (fun r ↦ ?_) j <;> simp

/-- Pushforward identity for `trajPMF (augmentedMDP M) π_aug.toHistoryPolicy`. -/
theorem trajPMF_augmented_markov_eq_map {X U N : Type*} {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π_aug : MarkovPolicy U (X × (N → ℝ)) T) :
    trajPMF (augmentedMDP M) π_aug.toHistoryPolicy =
      (trajPMF M (deaugmentPolicy M π_aug)).map (augmentTraj M T) := by
  refine prefixTrajPMF_augmented_eq_map M π_aug.toHistoryPolicy (deaugmentPolicy M π_aug)
    (fun t ω x ↦ ?_) T le_rfl
  simp only [markovPolicy_toHistoryPolicy_apply, deaugmentPolicy_apply, Fin.snoc_last]
  congr 2; ext i; exact Finset.sum_congr rfl fun r _ ↦ by rw [Fin.snoc_castSucc]

private lemma tsum_pmf_map_toReal_mul {α β : Type*} [Fintype α]
    (p : PMF α) (h : α → β) (f : β → ℝ) :
    ∑' b : β, ((p.map h) b).toReal * f b = ∑ a : α, (p a).toReal * f (h a) := by
  classical
  have h1 : ∀ b : β, ((p.map h) b).toReal * f b =
      ∑ a : α, if b = h a then (p a).toReal * f (h a) else 0 := fun b ↦ by
    rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) fun a ha ↦ (ha (Finset.mem_univ a)).elim,
      ENNReal.toReal_sum (fun a _ ↦ by by_cases hb : b = h a <;> simp [hb, PMF.apply_ne_top]),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases hb : b = h a <;> simp [hb]
  simp_rw [h1]
  exact (hasSum_sum fun a _ ↦ hasSum_ite_eq (h a) ((p a).toReal * f (h a))).tsum_eq

/-- Stage-wise state-action occupancy measure induced by `π` on `augmentedMDP M`. -/
noncomputable def augmentedOccupancy {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T)
    (t : Fin T) (xz : X × (N → ℝ)) (u : U) : ℝ :=
  ∑ ω : Fin T → X × U,
    @ite ℝ ((augmentTraj M T ω t).1 = xz ∧ (ω t).2 = u)
      (Classical.propDecidable _) (trajPMF M π ω).toReal 0

theorem augmentedOccupancy_def {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T)
    (t : Fin T) (xz : X × (N → ℝ)) (u : U) :
    augmentedOccupancy M π t xz u =
      ∑ ω : Fin T → X × U,
        @ite ℝ ((augmentTraj M T ω t).1 = xz ∧ (ω t).2 = u)
          (Classical.propDecidable _) (trajPMF M π ω).toReal 0 := by rfl

private noncomputable def augPrefixOccupancy {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T)
    (k : ℕ) (hk : k + 1 ≤ T) (xz : X × (N → ℝ)) (u : U) : ℝ :=
  ∑ ω : Fin (k + 1) → X × U,
    @ite ℝ ((augmentTraj M (k + 1) ω (Fin.last k)).1 = xz ∧ (ω (Fin.last k)).2 = u)
      (Classical.propDecidable _) (prefixTrajPMF M π (k + 1) hk ω).toReal 0

private lemma augmentedOccupancy_eq_prefix {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T)
    (t : Fin T) (xz : X × (N → ℝ)) (u : U) :
    augmentedOccupancy M π t xz u = augPrefixOccupancy M π t.1 t.2 xz u := by
  classical
  rw [augmentedOccupancy_def, augPrefixOccupancy]
  have hrew : (∑ ω : Fin T → X × U,
      @ite ℝ ((augmentTraj M T ω t).1 = xz ∧ (ω t).2 = u)
        (Classical.propDecidable _) (trajPMF M π ω).toReal 0) =
      ∑ ω : Fin T → X × U,
        if (augmentTraj M (t.1 + 1)
            (fun j : Fin (t.1 + 1) ↦ ω (Fin.castLE t.2 j)) (Fin.last t.1)).1 = xz ∧
          ((fun j : Fin (t.1 + 1) ↦ ω (Fin.castLE t.2 j)) (Fin.last t.1)).2 = u
        then (trajPMF M π ω).toReal else 0 :=
    Finset.sum_congr rfl fun ω _ ↦ ite_congr_prop _ Iff.rfl
  exact hrew.trans ((sum_trajPMF_prefix_ite M π t
    (fun ω' ↦ (augmentTraj M (t.1 + 1) ω' (Fin.last t.1)).1 = xz ∧
      (ω' (Fin.last t.1)).2 = u)).trans (Finset.sum_congr rfl fun ω _ ↦ ite_congr_prop _ Iff.rfl))

private lemma augPrefixOccupancy_nonneg {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T)
    (k : ℕ) (hk : k + 1 ≤ T) (xz : X × (N → ℝ)) (u : U) :
    0 ≤ augPrefixOccupancy M π k hk xz u := by
  classical
  exact Finset.sum_nonneg fun ω _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

private lemma augPrefixOccupancy_step {X U N : Type*} [Fintype X] [Fintype U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π₀ : HistoryPolicy U X T)
    (k : ℕ) (hk : k + 1 ≤ T) (xz : X × (N → ℝ)) (u : U) :
    augPrefixOccupancy M π₀ k hk xz u =
      ∑ ω : Fin k → X × U, (prefixTrajPMF M π₀ k (Nat.le_of_succ_le hk) ω).toReal *
        ((nextStateDist M k hk ω xz.1).toReal *
          @ite ℝ (xz.2 = fun i ↦ ∑ r : Fin k, M.stageCost i (ω r).1 (ω r).2)
            (Classical.propDecidable _)
            (π₀ ⟨k, hk⟩ (Fin.snoc (fun j ↦ (ω j).1) xz.1) (fun j ↦ (ω j).2) u).toReal 0) := by
  classical
  rw [augPrefixOccupancy]
  have hrew : (∑ ω' : Fin (k + 1) → X × U,
      @ite ℝ ((augmentTraj M (k + 1) ω' (Fin.last k)).1 = xz ∧ (ω' (Fin.last k)).2 = u)
        (Classical.propDecidable _) (prefixTrajPMF M π₀ (k + 1) hk ω').toReal 0) =
      ∑ ω' : Fin (k + 1) → X × U,
        (prefixTrajPMF M π₀ (k + 1) hk ω').toReal *
          (if (augmentTraj M (k + 1) ω' (Fin.last k)).1 = xz ∧ (ω' (Fin.last k)).2 = u
            then 1 else 0) :=
    Finset.sum_congr rfl fun ω' _ ↦ by split_ifs <;> ring
  rw [hrew, sum_prefix_step_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have haug : ∀ x' u', (augmentTraj M (k + 1) (Fin.snoc ω (x', u')) (Fin.last k)).1 =
      (x', fun i ↦ ∑ r : Fin k, M.stageCost i (ω r).1 (ω r).2) := fun x' u' ↦ by
    rw [augmentTraj_snoc, Fin.snoc_last]
  have hu2 : ∀ x' u', ((Fin.snoc (α := fun _ ↦ X × U) ω (x', u')) (Fin.last k)).2 = u' :=
    fun x' u' ↦ congrArg Prod.snd (Fin.snoc_last (α := fun _ ↦ X × U) (x', u') ω)
  simp_rw [haug, hu2]
  by_cases hz : xz.2 = fun i ↦ ∑ r : Fin k, M.stageCost i (ω r).1 (ω r).2
  · have hpair : ∀ x' : X,
        ((x', fun i ↦ ∑ r : Fin k, M.stageCost i (ω r).1 (ω r).2) = xz) ↔ x' = xz.1 :=
      fun x' ↦ ⟨fun h ↦ congrArg Prod.fst h, fun h ↦ Prod.ext h hz.symm⟩
    simp_rw [hpair, hz]
    have hxu : ∀ x' : X,
        (∑ u' : U, (π₀ ⟨k, hk⟩ (Fin.snoc (fun j ↦ (ω j).1) x') (fun j ↦ (ω j).2) u').toReal *
          (if x' = xz.1 ∧ u' = u then (1 : ℝ) else 0)) =
        if x' = xz.1 then
          (π₀ ⟨k, hk⟩ (Fin.snoc (fun j ↦ (ω j).1) xz.1) (fun j ↦ (ω j).2) u).toReal
        else 0 := fun x' ↦ by by_cases hx' : x' = xz.1 <;> simp [hx']
    simp_rw [hxu]; simp
  · have hne : ∀ x' : X, (x', fun i ↦ ∑ r : Fin k, M.stageCost i (ω r).1 (ω r).2) ≠ xz :=
      fun x' h ↦ hz (congrArg Prod.snd h).symm
    simp [hne, hz]

private lemma scale_aug_reconstruct {X U N : Type*}
    [Fintype X] [Fintype U] [Nonempty U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T)
    (k : ℕ) (hk : k + 1 ≤ T) (xz : X × (N → ℝ)) (u : U) :
    (∑ u' : U, augPrefixOccupancy M π k hk xz u') *
      (reconstructPolicy (augmentedOccupancy M π) ⟨k, hk⟩ xz u).toReal =
      augPrefixOccupancy M π k hk xz u := by
  classical
  simp_rw [← augmentedOccupancy_eq_prefix M π ⟨k, hk⟩]
  have hnonneg : ∀ u', 0 ≤ augmentedOccupancy M π ⟨k, hk⟩ xz u' := fun u' ↦ by
    rw [augmentedOccupancy_eq_prefix]; exact augPrefixOccupancy_nonneg M π k hk xz u'
  exact scale_reconstruct_eq hnonneg rfl
    (fun hpos u' ↦ reconstructPolicy_toReal_of_pos hnonneg hpos u') u

private lemma augPrefixOccupancy_deaugment_mul {X U N : Type*}
    [Fintype X] [Fintype U] [Nonempty U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T)
    (k : ℕ) (hk : k + 1 ≤ T) (xz : X × (N → ℝ)) (u : U) :
    augPrefixOccupancy M (deaugmentPolicy M (reconstructPolicy (augmentedOccupancy M π)))
        k hk xz u =
      (∑ ω : Fin k → X × U,
        (prefixTrajPMF M (deaugmentPolicy M (reconstructPolicy (augmentedOccupancy M π)))
          k (Nat.le_of_succ_le hk) ω).toReal *
          ((nextStateDist M k hk ω xz.1).toReal *
            @ite ℝ (xz.2 = fun i ↦ ∑ r : Fin k, M.stageCost i (ω r).1 (ω r).2)
              (Classical.propDecidable _) 1 0)) *
        (reconstructPolicy (augmentedOccupancy M π) ⟨k, hk⟩ xz u).toReal := by
  classical
  rw [augPrefixOccupancy_step, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hz : xz.2 = fun i ↦ ∑ r : Fin k, M.stageCost i (ω r).1 (ω r).2
  · have hpi : deaugmentPolicy M (reconstructPolicy (augmentedOccupancy M π)) ⟨k, hk⟩
        (Fin.snoc (fun j ↦ (ω j).1) xz.1) (fun j ↦ (ω j).2) =
        reconstructPolicy (augmentedOccupancy M π) ⟨k, hk⟩ xz := by
      simp only [deaugmentPolicy_apply, Fin.snoc_last]; simp_rw [Fin.snoc_castSucc]
      have hp : (xz.1, fun i ↦ ∑ r : Fin k, M.stageCost i (ω r).1 (ω r).2) = xz :=
        Prod.ext rfl hz.symm
      rw [hp]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn), hpi]; ring
  · simp [hz]

private lemma augPrefixOccupancy_deaugment_eq {X U N : Type*}
    [Fintype X] [Fintype U] [Nonempty U] {T : ℕ}
    (M : FiniteHorizonMDP X U N T) (π : HistoryPolicy U X T) :
    ∀ (k : ℕ) (hk : k + 1 ≤ T) (xz : X × (N → ℝ)) (u : U),
      augPrefixOccupancy M (deaugmentPolicy M (reconstructPolicy (augmentedOccupancy M π)))
        k hk xz u =
      augPrefixOccupancy M π k hk xz u := by
  classical
  let π_aug := reconstructPolicy (augmentedOccupancy M π)
  let π' := deaugmentPolicy M π_aug
  have hmass_eq : ∀ (k : ℕ) (hk : k + 1 ≤ T) (xz : X × (N → ℝ)),
      (∑ ω : Fin k → X × U,
        (prefixTrajPMF M π' k (Nat.le_of_succ_le hk) ω).toReal *
          ((nextStateDist M k hk ω xz.1).toReal *
            @ite ℝ (xz.2 = fun i ↦ ∑ r : Fin k, M.stageCost i (ω r).1 (ω r).2)
              (Classical.propDecidable _) 1 0)) =
      ∑ u' : U, augPrefixOccupancy M π k hk xz u' := by
    intro k
    induction k with
    | zero =>
      intro h1 xz
      simp_rw [augPrefixOccupancy_step]; rw [Finset.sum_comm]
      have hdef : (default : Fin 0 → X × U) = Fin.elim0 := Subsingleton.elim _ _
      simp only [Fintype.sum_unique, hdef, prefixTrajPMF_zero, PMF.pure_apply, ite_true,
        ENNReal.toReal_one, one_mul, nextStateDist]
      by_cases hz : xz.2 = fun i ↦
          ∑ r : Fin 0, M.stageCost i (Fin.elim0 r : X × U).1 (Fin.elim0 r : X × U).2
      · simp only [hz, ↓reduceIte, mul_one, ← Finset.mul_sum, pmf_sum_toReal_eq_one]
      · simp only [hz, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    | succ k ih =>
      intro hk2 xz
      have hk1 : k + 1 ≤ T := Nat.le_of_succ_le hk2
      have hsum_π : (∑ u' : U, augPrefixOccupancy M π (k + 1) hk2 xz u') =
          ∑ ω : Fin (k + 1) → X × U, (prefixTrajPMF M π (k + 1) hk1 ω).toReal *
            ((nextStateDist M (k + 1) hk2 ω xz.1).toReal *
              (if xz.2 = fun i ↦ ∑ r : Fin (k + 1), M.stageCost i (ω r).1 (ω r).2
                then (1 : ℝ) else 0)) := by
        simp_rw [augPrefixOccupancy_step]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        by_cases hz : xz.2 = fun i ↦ ∑ r : Fin (k + 1), M.stageCost i (ω r).1 (ω r).2 <;>
          simp [hz, pmf_sum_toReal_eq_one]
      rw [hsum_π]
      have hfac : ∀ π₀ : HistoryPolicy U X T,
          (∑ ω : Fin (k + 1) → X × U,
            (prefixTrajPMF M π₀ (k + 1) hk1 ω).toReal *
              ((nextStateDist M (k + 1) hk2 ω xz.1).toReal *
                @ite ℝ (xz.2 = fun i ↦ ∑ r : Fin (k + 1), M.stageCost i (ω r).1 (ω r).2)
                  (Classical.propDecidable _) 1 0)) =
          ∑ x' : X, ∑ u' : U, (M.trans ⟨k, hk1⟩ x' u' xz.1).toReal *
            ∑ ω : Fin (k + 1) → X × U,
              (if (ω (Fin.last k)).1 = x' ∧ (ω (Fin.last k)).2 = u' ∧
                  xz.2 = fun i ↦ ∑ r : Fin (k + 1), M.stageCost i (ω r).1 (ω r).2
                then (prefixTrajPMF M π₀ (k + 1) hk1 ω).toReal else 0) := fun π₀ ↦ by
        simp only [nextStateDist]
        have hrew : (∑ ω : Fin (k + 1) → X × U,
            (prefixTrajPMF M π₀ (k + 1) hk1 ω).toReal *
              ((M.trans ⟨k, hk1⟩ (ω (Fin.last k)).1 (ω (Fin.last k)).2 xz.1).toReal *
                @ite ℝ (xz.2 = fun i ↦ ∑ r : Fin (k + 1), M.stageCost i (ω r).1 (ω r).2)
                  (Classical.propDecidable _) 1 0)) =
            ∑ ω : Fin (k + 1) → X × U,
              ((prefixTrajPMF M π₀ (k + 1) hk1 ω).toReal *
                (if xz.2 = fun i ↦ ∑ r : Fin (k + 1), M.stageCost i (ω r).1 (ω r).2
                  then (1 : ℝ) else 0)) *
                (M.trans ⟨k, hk1⟩ (ω (Fin.last k)).1 (ω (Fin.last k)).2 xz.1).toReal :=
          Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        have hsp := sum_pair_ite_mul
          (fun ω : Fin (k + 1) → X × U ↦ (prefixTrajPMF M π₀ (k + 1) hk1 ω).toReal *
            (if xz.2 = fun i ↦ ∑ r : Fin (k + 1), M.stageCost i (ω r).1 (ω r).2
              then (1 : ℝ) else 0))
          (fun ω ↦ (ω (Fin.last k)).1) (fun ω ↦ (ω (Fin.last k)).2)
          (fun x' u' ↦ (M.trans ⟨k, hk1⟩ x' u' xz.1).toReal)
        rw [hrew, ← hsp]
        refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun u' _ ↦
          congrArg _ (Finset.sum_congr rfl fun ω _ ↦ ?_)
        by_cases h1 : (ω (Fin.last k)).1 = x' <;> by_cases h2 : (ω (Fin.last k)).2 = u' <;>
          by_cases h3 : xz.2 = fun i ↦ ∑ r : Fin (k + 1), M.stageCost i (ω r).1 (ω r).2 <;>
          simp [h1, h2, h3]
      rw [hfac π', hfac π]
      refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun u' _ ↦ congrArg _ ?_
      have hsplit : ∀ ω : Fin (k + 1) → X × U,
          (fun i ↦ ∑ r : Fin (k + 1), M.stageCost i (ω r).1 (ω r).2) =
            fun i ↦ (augmentTraj M (k + 1) ω (Fin.last k)).1.2 i +
              M.stageCost i (ω (Fin.last k)).1 (ω (Fin.last k)).2 := fun ω ↦ by
        ext i; rw [Fin.sum_univ_castSucc, augmentTraj_apply]; rfl
      by_cases hsub : ∃ z' : N → ℝ, xz.2 = fun i ↦ z' i + M.stageCost i x' u'
      · rcases hsub with ⟨z', hz'⟩
        have hzuniq : ∀ z'' : N → ℝ, (xz.2 = fun i ↦ z'' i + M.stageCost i x' u') → z'' = z' :=
          fun z'' hz'' ↦ funext fun i ↦ by have hi := congrFun (hz''.symm.trans hz') i; linarith
        have hcond : ∀ π₀ : HistoryPolicy U X T,
            (∑ ω : Fin (k + 1) → X × U,
              (if (ω (Fin.last k)).1 = x' ∧ (ω (Fin.last k)).2 = u' ∧
                  xz.2 = fun i ↦ ∑ r : Fin (k + 1), M.stageCost i (ω r).1 (ω r).2
                then (prefixTrajPMF M π₀ (k + 1) hk1 ω).toReal else 0)) =
            augPrefixOccupancy M π₀ k hk1 (x', z') u' := fun π₀ ↦ by
          rw [augPrefixOccupancy]
          refine Finset.sum_congr rfl fun ω _ ↦ ite_congr_prop _ ⟨?_, ?_⟩
          · rintro ⟨hx', hu', hxz⟩
            exact ⟨Prod.ext hx' (by rw [hsplit ω, hx', hu'] at hxz; exact hzuniq _ hxz), hu'⟩
          · rintro ⟨hp, hu'⟩
            have hx' : (ω (Fin.last k)).1 = x' := congrArg Prod.fst hp
            have hz'' : (augmentTraj M (k + 1) ω (Fin.last k)).1.2 = z' := congrArg Prod.snd hp
            exact ⟨hx', hu', by rw [hsplit ω, hz'', hx', hu']; exact hz'⟩
        rw [hcond π', hcond π, augPrefixOccupancy_deaugment_mul, ih hk1 (x', z')]
        exact scale_aug_reconstruct M π k hk1 (x', z') u'
      · have hzero : ∀ π₀ : HistoryPolicy U X T,
            (∑ ω : Fin (k + 1) → X × U,
              (if (ω (Fin.last k)).1 = x' ∧ (ω (Fin.last k)).2 = u' ∧
                  xz.2 = fun i ↦ ∑ r : Fin (k + 1), M.stageCost i (ω r).1 (ω r).2
                then (prefixTrajPMF M π₀ (k + 1) hk1 ω).toReal else 0)) = 0 := fun π₀ ↦
          Finset.sum_eq_zero fun ω _ ↦ ite_eq_right_iff.mpr fun ⟨hx', hu', hxz⟩ ↦
            False.elim (hsub ⟨(augmentTraj M (k + 1) ω (Fin.last k)).1.2,
              by rw [hxz, hsplit ω, hx', hu']⟩)
        rw [hzero π', hzero π]
  intro k hk xz u
  rw [augPrefixOccupancy_deaugment_mul, hmass_eq k hk xz]
  exact scale_aug_reconstruct M π k hk xz u

/-- **ECS State-Augmentation Theorem (trajectory form)**: on horizon `T = m + 1`, for any
history-dependent policy `π`, `ECS` dynamic welfare equals the expected terminal stage cost of
`augmentedMDP M` under `trajPMF M π`. -/
theorem ecsWelfare_eq_augmented_terminal {X U N : Type*} [Fintype X] [Fintype U] {m : ℕ}
    (M : FiniteHorizonMDP X U N (m + 1)) (π : HistoryPolicy U X (m + 1)) (C : (N → ℝ) → ℝ) :
    ecsWelfare C (trajPMF M π) (fun ω t i ↦ M.stageCost i (ω t).1 (ω t).2) =
      ∑ ω : Fin (m + 1) → X × U, (trajPMF M π ω).toReal * C (fun i ↦ (augmentedMDP M).stageCost i
        ((ω (Fin.last m)).1, fun j ↦ ∑ s : Fin m, M.stageCost j (ω s.castSucc).1 (ω s.castSucc).2)
        (ω (Fin.last m)).2) := by
  rw [ecsWelfare_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ congrArg _ (congrArg C (funext fun i ↦ ?_))
  rw [augmentedMDP_stageCost, Fin.sum_univ_castSucc]

/-- **ECS State-Augmentation Theorem (augmented trajectory distribution)**: `ECS` dynamic welfare
equals the terminal expected social cost over `trajPMF (augmentedMDP M) (augmentPolicy π)`. -/
theorem ecsWelfare_eq_augmented_terminal_traj {X U N : Type*} [Fintype X] [Fintype U] {m : ℕ}
    (M : FiniteHorizonMDP X U N (m + 1)) (π : HistoryPolicy U X (m + 1)) (C : (N → ℝ) → ℝ) :
    ecsWelfare C (trajPMF M π) (fun ω t i ↦ M.stageCost i (ω t).1 (ω t).2) =
      ∑' Ω' : Fin (m + 1) → (X × (N → ℝ)) × U,
        (trajPMF (augmentedMDP M) (augmentPolicy π) Ω').toReal *
          C (fun i ↦ (augmentedMDP M).stageCost i (Ω' (Fin.last m)).1 (Ω' (Fin.last m)).2) := by
  rw [trajPMF_augmented_eq_map, tsum_pmf_map_toReal_mul, ecsWelfare_eq_augmented_terminal]
  refine Finset.sum_congr rfl fun ω _ ↦ congrArg _ (congrArg C (funext fun i ↦ ?_))
  simp only [augmentedMDP_stageCost, augmentTraj_apply]; rfl

private lemma sum_augmentedOccupancy_last {X U N : Type*} [Fintype X] [Fintype U] {m : ℕ}
    (M : FiniteHorizonMDP X U N (m + 1)) (π₀ : HistoryPolicy U X (m + 1))
    (C : (N → ℝ) → ℝ) (S : Finset (X × (N → ℝ)))
    (hS : ∀ ω : Fin (m + 1) → X × U, (augmentTraj M (m + 1) ω (Fin.last m)).1 ∈ S) :
    (∑ ω : Fin (m + 1) → X × U, (trajPMF M π₀ ω).toReal * C (fun i ↦ (augmentedMDP M).stageCost i
      (augmentTraj M (m + 1) ω (Fin.last m)).1 (augmentTraj M (m + 1) ω (Fin.last m)).2)) =
    ∑ xz ∈ S, ∑ u : U, augmentedOccupancy M π₀ (Fin.last m) xz u *
      C (fun i ↦ (augmentedMDP M).stageCost i xz u) := by
  classical
  simp_rw [augmentedOccupancy_def, Finset.sum_mul]
  rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := S)]; rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset U))]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem _ (hS ω)]
  · rw [Finset.sum_eq_single_of_mem (ω (Fin.last m)).2 (Finset.mem_univ _)]
    · rw [ite_eq_left ⟨rfl, rfl⟩, augmentTraj_apply]
    · intro u _ hu
      rw [ite_eq_right (fun h ↦ hu h.2.symm), zero_mul]
  · intro xz _ hxz
    exact Finset.sum_eq_zero fun u _ ↦ by rw [ite_eq_right (fun h ↦ hxz h.1.symm), zero_mul]

/-- **ECS State-Augmentation Theorem (Markovian realization on `X × (N → ℝ)`)**: the Markovian
policy `reconstructPolicy (augmentedOccupancy M π)` on `X × (N → ℝ)` achieves the exact same `ECS`
dynamic welfare as `π`. -/
theorem ecsWelfare_eq_augmented_terminal_markov {X U N : Type*}
    [Fintype X] [Fintype U] [Nonempty U] {m : ℕ}
    (M : FiniteHorizonMDP X U N (m + 1)) (π : HistoryPolicy U X (m + 1)) (C : (N → ℝ) → ℝ) :
    ecsWelfare C (trajPMF M π) (fun ω t i ↦ M.stageCost i (ω t).1 (ω t).2) =
      ∑' Ω' : Fin (m + 1) → (X × (N → ℝ)) × U,
        (trajPMF (augmentedMDP M)
          (reconstructPolicy (augmentedOccupancy M π)).toHistoryPolicy Ω').toReal *
          C (fun i ↦ (augmentedMDP M).stageCost i (Ω' (Fin.last m)).1 (Ω' (Fin.last m)).2) := by
  classical
  let π' := deaugmentPolicy M (reconstructPolicy (augmentedOccupancy M π))
  rw [trajPMF_augmented_markov_eq_map, tsum_pmf_map_toReal_mul]
  let S : Finset (X × (N → ℝ)) :=
    Finset.univ.image (fun ω : Fin (m + 1) → X × U ↦ (augmentTraj M (m + 1) ω (Fin.last m)).1)
  have hS : ∀ ω : Fin (m + 1) → X × U, (augmentTraj M (m + 1) ω (Fin.last m)).1 ∈ S :=
    fun ω ↦ Finset.mem_image_of_mem _ (Finset.mem_univ ω)
  have heqsum :
      (∑ xz ∈ S, ∑ u : U, augmentedOccupancy M π' (Fin.last m) xz u *
        C (fun i ↦ (augmentedMDP M).stageCost i xz u)) =
      ∑ xz ∈ S, ∑ u : U, augmentedOccupancy M π (Fin.last m) xz u *
        C (fun i ↦ (augmentedMDP M).stageCost i xz u) :=
    Finset.sum_congr rfl fun xz _ ↦ Finset.sum_congr rfl fun u _ ↦ by
      rw [augmentedOccupancy_eq_prefix, augmentedOccupancy_eq_prefix]
      simp only [Fin.val_last]
      exact congrArg (· * _) (augPrefixOccupancy_deaugment_eq M π m le_rfl xz u)
  rw [sum_augmentedOccupancy_last M π' C S hS, heqsum, ← sum_augmentedOccupancy_last M π C S hS]
  exact (ecsWelfare_eq_augmented_terminal_traj M π C).trans
    (by rw [trajPMF_augmented_eq_map, tsum_pmf_map_toReal_mul])

/-- Existence of a Markovian policy on `X × (N → ℝ)` achieving the `ECS` dynamic welfare of `π`. -/
theorem exists_markovPolicy_augmented_ecsWelfare {X U N : Type*}
    [Fintype X] [Fintype U] [Nonempty U] {m : ℕ}
    (M : FiniteHorizonMDP X U N (m + 1)) (π : HistoryPolicy U X (m + 1)) (C : (N → ℝ) → ℝ) :
    ∃ πm : MarkovPolicy U (X × (N → ℝ)) (m + 1),
      ecsWelfare C (trajPMF M π) (fun ω t i ↦ M.stageCost i (ω t).1 (ω t).2) =
        ∑' Ω' : Fin (m + 1) → (X × (N → ℝ)) × U,
          (trajPMF (augmentedMDP M) πm.toHistoryPolicy Ω').toReal *
            C (fun i ↦ (augmentedMDP M).stageCost i (Ω' (Fin.last m)).1 (Ω' (Fin.last m)).2) :=
  ⟨reconstructPolicy (augmentedOccupancy M π), ecsWelfare_eq_augmented_terminal_markov M π C⟩

end FiniteHorizonMDP

/-! ### 3. Dissipative welfarist economic MPC and averaged social welfare -/

section DissipativeMPC

/-- Strict dissipativity of `f : X → U → X` and social stage cost `C(J(·, x, u))`. -/
def IsStrictlyDissipative {X U N : Type*} [SeminormedAddCommGroup X]
    (f : X → U → X) (C : (N → ℝ) → ℝ) (J : N → X → U → ℝ)
    (xs : X) (us : U) (lam : X → ℝ) (rho : ℝ → ℝ) : Prop :=
  ∀ x u, lam (f x u) - lam x ≤ (C (fun i ↦ J i x u) - C (fun i ↦ J i xs us)) - rho ‖x - xs‖

theorem isStrictlyDissipative_def {X U N : Type*} [SeminormedAddCommGroup X]
    (f : X → U → X) (C : (N → ℝ) → ℝ) (J : N → X → U → ℝ)
    (xs : X) (us : U) (lam : X → ℝ) (rho : ℝ → ℝ) : IsStrictlyDissipative f C J xs us lam rho =
      (∀ x u, lam (f x u) - lam x ≤
        (C (fun i ↦ J i x u) - C (fun i ↦ J i xs us)) - rho ‖x - xs‖) := by rfl
@[grind =] lemma isStrictlyDissipative_iff {X U N : Type*} [SeminormedAddCommGroup X]
    (f : X → U → X) (C : (N → ℝ) → ℝ) (J : N → X → U → ℝ)
    (xs : X) (us : U) (lam : X → ℝ) (rho : ℝ → ℝ) : IsStrictlyDissipative f C J xs us lam rho ↔
      ∀ x u, lam (f x u) - lam x ≤
        (C (fun i ↦ J i x u) - C (fun i ↦ J i xs us)) - rho ‖x - xs‖ := by rfl

/-- Rotated social stage cost `C(J(·, x, u)) - C(J(·, xs, us)) + lam(x) - lam(f(x, u))`. -/
def rotatedStageCost {X U N : Type*} (C : (N → ℝ) → ℝ) (J : N → X → U → ℝ) (f : X → U → X)
    (xs : X) (us : U) (lam : X → ℝ) (x : X) (u : U) : ℝ :=
  C (fun i ↦ J i x u) - C (fun i ↦ J i xs us) + lam x - lam (f x u)

theorem rotatedStageCost_def {X U N : Type*} (C : (N → ℝ) → ℝ) (J : N → X → U → ℝ)
    (f : X → U → X) (xs : X) (us : U) (lam : X → ℝ) (x : X) (u : U) :
    rotatedStageCost C J f xs us lam x u =
      C (fun i ↦ J i x u) - C (fun i ↦ J i xs us) + lam x - lam (f x u) := by rfl
@[simp, grind =] lemma rotatedStageCost_apply {X U N : Type*} (C : (N → ℝ) → ℝ)
    (J : N → X → U → ℝ) (f : X → U → X) (xs : X) (us : U) (lam : X → ℝ) (x : X) (u : U) :
    rotatedStageCost C J f xs us lam x u =
      C (fun i ↦ J i x u) - C (fun i ↦ J i xs us) + lam x - lam (f x u) := by rfl

/-- Lower bound `rho ‖x - xs‖ ≤ rotatedStageCost` under strict dissipativity. -/
theorem le_rotatedStageCost_of_isStrictlyDissipative {X U N : Type*} [SeminormedAddCommGroup X]
    {f : X → U → X} {C : (N → ℝ) → ℝ} {J : N → X → U → ℝ}
    {xs : X} {us : U} {lam : X → ℝ} {rho : ℝ → ℝ}
    (hdiss : IsStrictlyDissipative f C J xs us lam rho) (x : X) (u : U) :
    rho ‖x - xs‖ ≤ rotatedStageCost C J f xs us lam x u := by
  have h := hdiss x u; rw [rotatedStageCost_apply]; linarith

/-- Nonnegativity of `rotatedStageCost` when `rho` is nonnegative on `[0, ∞)`. -/
theorem rotatedStageCost_nonneg_of_isStrictlyDissipative {X U N : Type*} [SeminormedAddCommGroup X]
    {f : X → U → X} {C : (N → ℝ) → ℝ} {J : N → X → U → ℝ}
    {xs : X} {us : U} {lam : X → ℝ} {rho : ℝ → ℝ}
    (hdiss : IsStrictlyDissipative f C J xs us lam rho)
    (hrho : ∀ r, 0 ≤ r → 0 ≤ rho r) (x : X) (u : U) :
    0 ≤ rotatedStageCost C J f xs us lam x u :=
  (hrho ‖x - xs‖ (norm_nonneg _)).trans (le_rotatedStageCost_of_isStrictlyDissipative hdiss x u)

/-- Nonnegativity of `rotatedStageCost` when `rho` is monotone with `rho 0 = 0`. -/
theorem rotatedStageCost_nonneg_of_mono {X U N : Type*} [SeminormedAddCommGroup X]
    {f : X → U → X} {C : (N → ℝ) → ℝ} {J : N → X → U → ℝ}
    {xs : X} {us : U} {lam : X → ℝ} {rho : ℝ → ℝ}
    (hdiss : IsStrictlyDissipative f C J xs us lam rho)
    (hmono : Monotone rho) (h0 : rho 0 = 0) (x : X) (u : U) :
    0 ≤ rotatedStageCost C J f xs us lam x u :=
  rotatedStageCost_nonneg_of_isStrictlyDissipative hdiss (fun _ hr ↦ h0 ▸ hmono hr) x u

/-- Vanishing of `rotatedStageCost` at an equilibrium `(xs, us)` (`f xs us = xs`). -/
theorem rotatedStageCost_steadyState {X U N : Type*} (C : (N → ℝ) → ℝ) (J : N → X → U → ℝ)
    (f : X → U → X) {xs : X} {us : U} (hxs : f xs us = xs) (lam : X → ℝ) :
    rotatedStageCost C J f xs us lam xs us = 0 := by rw [rotatedStageCost_apply, hxs]; ring

/-- Telescoping identity for `rotatedStageCost` summed along
`PaperLib.Dynamics.stateRollout (fun _ ↦ f)`. -/
theorem sum_rotatedStageCost_eq {X U N : Type*}
    (C : (N → ℝ) → ℝ) (J : N → X → U → ℝ) (f : X → U → X)
    (xs : X) (us : U) (lam : X → ℝ) (x₀ : X) (uSeq : ℕ → U) (K : ℕ) :
    ∑ k ∈ Finset.range K,
      rotatedStageCost C J f xs us lam
        (PaperLib.Dynamics.stateRollout (fun _ ↦ f) x₀ uSeq k) (uSeq k) =
      (∑ k ∈ Finset.range K,
        (C (fun i ↦ J i (PaperLib.Dynamics.stateRollout (fun _ ↦ f) x₀ uSeq k) (uSeq k)) -
          C (fun i ↦ J i xs us))) +
        (lam x₀ - lam (PaperLib.Dynamics.stateRollout (fun _ ↦ f) x₀ uSeq K)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, rotatedStageCost_apply,
      PaperLib.Dynamics.stateRollout_succ]; ring

/-- Asymptotic convergence `‖x k - xs‖ → 0` under rotated Lyapunov descent. -/
theorem tendsto_norm_sub_of_rotated_descent {X : Type*} [SeminormedAddCommGroup X]
    {V : X → ℝ} {xs : X} {x : ℕ → X} {rho : ℝ → ℝ}
    (hmono : Monotone rho) (hrho0 : rho 0 = 0) (hrhopos : ∀ r > 0, 0 < rho r)
    (hlower : ∀ y, rho ‖y - xs‖ ≤ V y)
    (hdesc : ∀ k, V (x (k + 1)) - V (x k) ≤ -rho ‖x k - xs‖) :
    Filter.Tendsto (fun k ↦ ‖x k - xs‖) Filter.atTop (nhds 0) := by
  have hnonneg : ∀ k, 0 ≤ rho ‖x k - xs‖ := fun k ↦ hrho0 ▸ hmono (norm_nonneg (x k - xs))
  have hantitone : Antitone (fun k ↦ V (x k)) :=
    antitone_nat_of_succ_le fun k ↦ by linarith [hdesc k, hnonneg k]
  have hlim := tendsto_atTop_ciInf hantitone
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hnonneg k).trans (hlower (x k))⟩
  have hdiff : Filter.Tendsto (fun k ↦ V (x k) - V (x (k + 1))) Filter.atTop (nhds 0) := by
    simpa only [sub_self] using hlim.sub ((Filter.tendsto_add_atTop_iff_nat 1).mpr hlim)
  have hrho : Filter.Tendsto (fun k ↦ rho ‖x k - xs‖) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff hnonneg
      (fun k ↦ by linarith [hdesc k])
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hrho (rho ε) (hrhopos ε hε)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra hle; push Not at hle
  have h2 := hK k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg k)] at h2
  linarith [hmono hle]

/-- Lyapunov stability under rotated descent when `V xs = 0` and `V` is continuous at `xs`. -/
theorem lyapunovStable_of_rotated_descent {X : Type*} [SeminormedAddCommGroup X]
    {V : X → ℝ} {xs : X} {rho : ℝ → ℝ}
    (hmono : Monotone rho) (hrho0 : rho 0 = 0) (hrhopos : ∀ r > 0, 0 < rho r)
    (hlower : ∀ y, rho ‖y - xs‖ ≤ V y) (hVxs : V xs = 0) (hcont : ContinuousAt V xs) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X,
      (∀ k, V (x (k + 1)) - V (x k) ≤ -rho ‖x k - xs‖) →
      ‖x 0 - xs‖ < δ → ∀ k, ‖x k - xs‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hVδ⟩ := Metric.continuousAt_iff.mp hcont (rho ε) (hrhopos ε hε)
  refine ⟨δ, hδ, fun x hdesc hx0 k ↦ ?_⟩
  have hnonneg : ∀ j, 0 ≤ rho ‖x j - xs‖ := fun j ↦ hrho0 ▸ hmono (norm_nonneg (x j - xs))
  have hVk_le : V (x k) ≤ V (x 0) := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (by linarith [hdesc k, hnonneg k] : V (x (k + 1)) ≤ V (x k)).trans ih
  have hV0_lt : V (x 0) < rho ε := by
    have hdist : dist (V (x 0)) (V xs) < rho ε := hVδ (by simpa [dist_eq_norm] using hx0)
    rw [hVxs, Real.dist_eq, sub_zero] at hdist; exact (abs_lt.mp hdist).2
  by_contra hle; push Not at hle; linarith [hmono hle, hlower (x k)]

/-- Closed-loop Lyapunov stability for an autonomous feedback map `g : X → X`. -/
theorem lyapunovStable_of_rotated_descent_map {X : Type*} [SeminormedAddCommGroup X]
    {g : X → X} {V : X → ℝ} {xs : X} {rho : ℝ → ℝ}
    (hmono : Monotone rho) (hrho0 : rho 0 = 0) (hrhopos : ∀ r > 0, 0 < rho r)
    (hlower : ∀ y, rho ‖y - xs‖ ≤ V y) (hVxs : V xs = 0) (hcont : ContinuousAt V xs)
    (hstep : ∀ y, V (g y) - V y ≤ -rho ‖y - xs‖) :
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ : X, ‖x₀ - xs‖ < δ → ∀ k : ℕ, ‖g^[k] x₀ - xs‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hstab⟩ :=
    lyapunovStable_of_rotated_descent hmono hrho0 hrhopos hlower hVxs hcont ε hε
  exact ⟨δ, hδ, fun x₀ hx₀ k ↦ hstab (fun j ↦ g^[j] x₀)
    (fun j ↦ (Function.iterate_succ_apply' g j x₀).symm ▸ hstep (g^[j] x₀)) hx₀ k⟩

private lemma avg_cost_eventually_le {V c : ℕ → ℝ} {cBar : ℝ}
    (hV : ∀ k, V (k + 1) ≤ V k - c k + cBar) (hM : ∃ M : ℝ, ∀ k, M ≤ V k) :
    ∀ᶠ K : ℕ in Filter.atTop,
      (∑ k ∈ Finset.range K, c k) / (K : ℝ) ≤ cBar + (V 0 - hM.choose) / (K : ℝ) := by
  have hMspec := hM.choose_spec; refine Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsum : (∑ k ∈ Finset.range K, c k) ≤ (K : ℝ) * cBar + (V 0 - V K) := by
    clear hK hKpos; induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, Nat.cast_succ]; linarith [hV K]
  rw [div_le_iff₀ hKpos]
  have hmul : (cBar + (V 0 - hM.choose) / (K : ℝ)) * (K : ℝ) =
      (K : ℝ) * cBar + (V 0 - hM.choose) := by field_simp
  linarith [hMspec K]

private lemma tendsto_cBar_add_div (cBar a : ℝ) :
    Filter.Tendsto (fun K : ℕ ↦ cBar + a / (K : ℝ)) Filter.atTop (nhds cBar) := by
  simpa only [add_zero] using
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))

private lemma isBoundedUnder_avg_of_bddBelow {c : ℕ → ℝ} {B : ℝ} (hB : ∀ k, B ≤ c k) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun K : ℕ ↦ (∑ k ∈ Finset.range K, c k) / (K : ℝ)) := by
  refine ⟨B, Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩⟩
  change B ≤ (∑ k ∈ Finset.range K, c k) / (K : ℝ)
  rw [le_div_iff₀ (Nat.cast_pos.mpr hK)]
  calc B * (K : ℝ) = ∑ _ ∈ Finset.range K, B := by simp [mul_comm]
    _ ≤ ∑ k ∈ Finset.range K, c k := Finset.sum_le_sum fun k _ ↦ hB k

/-- Unconditional `EReal` time-averaged welfare bound. -/
theorem averaged_welfare_liminf_le_ereal {V c : ℕ → ℝ} {cBar : ℝ}
    (hV : ∀ k, V (k + 1) ≤ V k - c k + cBar) (hM : ∃ M : ℝ, ∀ k, M ≤ V k) :
    Filter.liminf (fun K : ℕ ↦ (((∑ k ∈ Finset.range K, c k) / (K : ℝ)) : EReal))
      Filter.atTop ≤ (cBar : EReal) :=
  (Filter.liminf_le_liminf
    (by filter_upwards [avg_cost_eventually_le hV hM] with K hK; exact EReal.coe_le_coe_iff.mpr hK)
    ).trans_eq (EReal.tendsto_coe.mpr (tendsto_cBar_add_div cBar (V 0 - hM.choose))).liminf_eq

/-- Time-averaged welfare bound in `ℝ` under an explicit `IsBoundedUnder` lower bound. -/
theorem averaged_welfare_liminf_le_of_isBoundedUnder {V c : ℕ → ℝ} {cBar : ℝ}
    (hV : ∀ k, V (k + 1) ≤ V k - c k + cBar) (hM : ∃ M : ℝ, ∀ k, M ≤ V k)
    (hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun K : ℕ ↦ (∑ k ∈ Finset.range K, c k) / (K : ℝ))) :
    Filter.liminf (fun K : ℕ ↦ (∑ k ∈ Finset.range K, c k) / (K : ℝ))
      Filter.atTop ≤ cBar := by
  have hlim := tendsto_cBar_add_div cBar (V 0 - hM.choose)
  exact (Filter.liminf_le_liminf (avg_cost_eventually_le hV hM) hbdd
    hlim.isBoundedUnder_le.isCoboundedUnder_ge).trans_eq hlim.liminf_eq

/-- Time-averaged welfare `limsup` bound when the stage costs `c k` are bounded below. -/
theorem averaged_welfare_limsup_le {V c : ℕ → ℝ} {cBar : ℝ}
    (hV : ∀ k, V (k + 1) ≤ V k - c k + cBar) (hM : ∃ M : ℝ, ∀ k, M ≤ V k)
    (hc : ∃ B : ℝ, ∀ k, B ≤ c k) :
    Filter.limsup (fun K : ℕ ↦ (∑ k ∈ Finset.range K, c k) / (K : ℝ))
      Filter.atTop ≤ cBar := by
  rcases hc with ⟨B, hB⟩; have hlim := tendsto_cBar_add_div cBar (V 0 - hM.choose)
  exact (Filter.limsup_le_limsup (avg_cost_eventually_le hV hM)
    (isBoundedUnder_avg_of_bddBelow hB).isCoboundedUnder_le
    hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq

/-- Time-averaged welfare `liminf` bound when `V` and `c` are bounded below. -/
theorem averaged_welfare_liminf_le {V c : ℕ → ℝ} {cBar : ℝ}
    (hV : ∀ k, V (k + 1) ≤ V k - c k + cBar) (hM : ∃ M : ℝ, ∀ k, M ≤ V k)
    (hc : ∃ B : ℝ, ∀ k, B ≤ c k) :
    Filter.liminf (fun K : ℕ ↦ (∑ k ∈ Finset.range K, c k) / (K : ℝ))
      Filter.atTop ≤ cBar :=
  let ⟨_, hB⟩ := hc
  averaged_welfare_liminf_le_of_isBoundedUnder hV hM (isBoundedUnder_avg_of_bddBelow hB)

end DissipativeMPC

/-! ### 4. Canonical benchmark witnesses -/

section Witnesses

lemma bernoulliHalf_sum_eq_one : ∑ _ : Bool, (1 / 2 : ENNReal) = 1 := by
  simp only [Fintype.sum_bool, one_div]; rw [← two_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- Uniform Bernoulli probability mass function on `Bool`. -/
noncomputable def bernoulliHalfPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ENNReal)) bernoulliHalf_sum_eq_one
@[simp, grind =] lemma bernoulliHalfPMF_apply (b : Bool) :
    bernoulliHalfPMF b = (1 / 2 : ENNReal) := by exact PMF.ofFintype_apply _ b

/-- Strict convex separation witness: `sceWelfare < secWelfare` and `cesWelfare < ecsWelfare`. -/
theorem exists_strict_dynamicWelfare_convex_gap :
    ∃ (C : (Fin 2 → ℝ) → ℝ) (μ : PMF Bool) (J : Bool → Fin 2 → Fin 2 → ℝ),
      ConvexOn ℝ Set.univ C ∧ sceWelfare C μ J < secWelfare C μ J ∧
        cesWelfare C μ J < ecsWelfare C μ J := by
  let C : (Fin 2 → ℝ) → ℝ := fun u ↦ (u 0) ^ 2 + (u 1) ^ 2
  let J : Bool → Fin 2 → Fin 2 → ℝ := fun b _ i ↦
    if b then (if i = 0 then 2 else 0) else (if i = 0 then 0 else 2)
  have hpow : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := Even.convexOn_pow (by decide : Even 2)
  refine ⟨C, bernoulliHalfPMF, J,
    (hpow.comp_linearMap (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)).add
      (hpow.comp_linearMap (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)), ?_, ?_⟩ <;>
    · simp only [sceWelfare_apply, secWelfare_apply, cesWelfare_apply, ecsWelfare_apply,
        Fin.sum_univ_two, Fintype.sum_bool, bernoulliHalfPMF_apply, ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_ofNat]
      norm_num [C, J]

/-- Canonical non-degenerate `FiniteHorizonMDP` witness on `Bool` states, `Bool` actions, `Fin 2`
agents, and horizon `2`. -/
noncomputable def benchmarkMDP : FiniteHorizonMDP Bool Bool (Fin 2) 2 where
  init := bernoulliHalfPMF
  trans _ x u := PMF.pure (xor x u)
  stageCost i x u := if i = 0 then (if x then 1 else 0) else (if u then 2 else 1)

-- Occupancy-measure feasibility and policy-reconstruction witness on `benchmarkMDP`.
example (π : MarkovPolicy Bool Bool 2 := fun _ _ ↦ bernoulliHalfPMF) :
    IsFeasibleOccupancy benchmarkMDP (occupancyMeasure benchmarkMDP π.toHistoryPolicy) ∧
      occupancyMeasure benchmarkMDP
        (reconstructPolicy (occupancyMeasure benchmarkMDP π.toHistoryPolicy)).toHistoryPolicy =
        occupancyMeasure benchmarkMDP π.toHistoryPolicy :=
  ⟨occupancyMeasure_isFeasible benchmarkMDP π,
    occupancyMeasure_reconstructPolicy_eq benchmarkMDP (occupancyMeasure_isFeasible benchmarkMDP π)⟩

-- Strict dissipativity and steady-state rotated stage-cost witness on a contracting system.
example :
    let f : ℝ → ℝ → ℝ := fun x u ↦ x / 2 + u
    let C : (Fin 2 → ℝ) → ℝ := fun v ↦ v 0 + v 1
    let J : Fin 2 → ℝ → ℝ → ℝ := fun i x u ↦ if i = 0 then x ^ 2 else u ^ 2
    IsStrictlyDissipative f C J 0 0 (fun _ ↦ 0) (· ^ 2) ∧
      rotatedStageCost C J f 0 0 (fun _ ↦ 0) 0 0 = 0 := by
  refine ⟨fun x u ↦ ?_, rotatedStageCost_steadyState _ _ _ (by norm_num) _⟩
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, ne_eq, zero_pow, OfNat.ofNat_ne_zero,
    not_false_eq_true, add_zero, sub_zero, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg x, sq_nonneg u]

end Witnesses
end PaperLib.SocialChoice
