module

public import PaperLib.ModelTheory.Saturation.HyperfinitePartition
public import PaperLib.ModelTheory.Saturation.SIntegrability
public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Filter.FilterProduct

/-!
# Class D Processes, Finite-Partition Compensators, and Rao's Uniform Integrability Theorem

Reusable probability-theoretic foundations on `Set.Icc (0 : ℝ) 1` for the Doob–Meyer
decomposition via Rao's uniform integrability theorem and discrete finite-partition compensators.
All declarations compile under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.IsClassD`: uniform integrability of stopped values $\{X_\tau\}$ over
  finite-range $\mathcal{F}$-stopping times $\tau : \Omega \to [0, 1]$.
- `PaperLib.ProbabilityTheory.partitionNodeLeft`, `PaperLib.ProbabilityTheory.partitionNodeRight`:
  consecutive sorted endpoints $t_j < t_{j+1}$ of a finite partition $P \subseteq [0, 1]$.
- `PaperLib.ProbabilityTheory.partitionCompensatorStep`,
  `PaperLib.ProbabilityTheory.partitionCompensator`: nonnegative left-adapted increment sums
  $A^P_t = \sum_{t_{j+1} \le t} \max(0, \mathbb{E}[X_{t_{j+1}} - X_{t_j} \mid \mathcal{F}_{t_j}])$.
- `PaperLib.ProbabilityTheory.raoStoppingTime`: finite-range stopping time
  $\tau_k = \max\{t \in P : t = 0 \lor A^P_t \le k\}$.

## Main results

- `PaperLib.ProbabilityTheory.isClassD_iff`,
  `PaperLib.ProbabilityTheory.isClassD_of_uniformIntegrable_all_stoppingTimes`,
  `PaperLib.ProbabilityTheory.isClassD_of_bounded`,
  `PaperLib.ProbabilityTheory.isClassD_of_monotone_nonneg_integrable`,
  `PaperLib.ProbabilityTheory.IsClassD.exists_pos_forall_setIntegral_lt`: characterization,
  sufficient criteria, and uniform small-set integral bounds for Class D processes.
- `PaperLib.ProbabilityTheory.isStronglyPredictable_partitionCompensator`,
  `PaperLib.ProbabilityTheory.partitionCompensatorStep_ae_eq`,
  `PaperLib.ProbabilityTheory.integral_partitionCompensator_one`,
  `PaperLib.ProbabilityTheory.partitionCompensator_ae_eq_sub_condExp`,
  `PaperLib.ProbabilityTheory.partitionCompensator_congr_martingale`: predictability, nodal
  conditional-expectation representation, terminal expectation, and martingale invariance of
  finite-partition discrete compensators.
- `PaperLib.ProbabilityTheory.isStoppingTime_raoStoppingTime`,
  `PaperLib.ProbabilityTheory.finite_range_raoStoppingTime`,
  `PaperLib.ProbabilityTheory.integral_sub_raoStoppingTime_eq`,
  `PaperLib.ProbabilityTheory.measureReal_ge_partitionCompensator_one_le`,
  `PaperLib.ProbabilityTheory.rao_setIntegral_partitionCompensator_one_le`,
  `PaperLib.ProbabilityTheory.exists_forall_setIntegral_partitionCompensator_one_lt`,
  `PaperLib.ProbabilityTheory.uniformIntegrable_partitionCompensator_one`,
  `PaperLib.ProbabilityTheory.isSIntegrable_partitionCompensator_one`: Rao's stopping-time
  estimates, uniform integrability of $\{A^P_1\}$, and $S$-integrability along
  `Ultrafilter.hyperfiniteUnitPartitionStage`.

## References

- P.-A. Meyer, *A decomposition theorem for supermartingales*, Illinois J. Math. 6 (1962),
  doi:10.1215/ijm/1255632318.
- K. M. Rao, *On decomposition theorems of Meyer*, Math. Scand. 24 (1969),
  doi:10.7146/math.scand.a-10920.
- C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B: Theory of Martingales*,
  North-Holland (1982), doi:10.1016/s0304-0208(08)x7175-0.
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer (1998),
  doi:10.1007/978-1-4612-0949-2.
- M. Beiglböck, W. Schachermayer, and B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. 122 (2012), doi:10.1016/j.spa.2011.12.001.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021),
  doi:10.1007/978-3-030-61871-1.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section ClassD

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A real-valued stochastic process $X$ on $[0, 1]$ is of Class D with respect to $(\mathcal{F},
P)$ if the stopped values $\{X_\tau\}$ over all finite-range $\mathcal{F}$-stopping times
$\tau : \Omega \to [0, 1]$ form a uniformly integrable family in $L^1(P)$. -/
def IsClassD (ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ) (P : Measure Ω)
    (X : Set.Icc (0 : ℝ) 1 → Ω → ℝ) : Prop :=
  UniformIntegrable
    (fun τ : {τ : Ω → Set.Icc (0 : ℝ) 1 //
        IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop (Set.Icc (0 : ℝ) 1))) ∧ (Set.range τ).Finite} ↦
      stoppedValue X (fun ω ↦ (τ.1 ω : WithTop (Set.Icc (0 : ℝ) 1)))) 1 P

/-- Characterization of `PaperLib.ProbabilityTheory.IsClassD` in terms of uniform integrability
of stopped values over finite-range stopping times. -/
@[grind =] lemma isClassD_iff (ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ) (P : Measure Ω)
    (X : Set.Icc (0 : ℝ) 1 → Ω → ℝ) :
    IsClassD ℱ P X ↔ UniformIntegrable (fun τ : {τ : Ω → Set.Icc (0 : ℝ) 1 //
      IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop (Set.Icc (0 : ℝ) 1))) ∧ (Set.range τ).Finite} ↦
      stoppedValue X (fun ω ↦ (τ.1 ω : WithTop (Set.Icc (0 : ℝ) 1)))) 1 P := by exact Iff.rfl

private lemma stronglyMeasurable_stoppedValue_of_finite_range
    {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ} {X : Set.Icc (0 : ℝ) 1 → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) {τ : Ω → Set.Icc (0 : ℝ) 1}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop (Set.Icc (0 : ℝ) 1))))
    (hfin : (Set.range τ).Finite) :
    StronglyMeasurable (stoppedValue X (fun ω ↦ (τ ω : WithTop (Set.Icc (0 : ℝ) 1)))) := by
  classical
  rw [stoppedValue_eq_of_mem_finset (s := hfin.toFinset)
    fun ω ↦ ⟨τ ω, hfin.mem_toFinset.mpr ⟨ω, rfl⟩, rfl⟩]
  refine Finset.stronglyMeasurable_sum (M := ℝ) _ fun t _ ↦ ((hX t).mono (ℱ.le t)).indicator ?_
  have hcnt : (Set.range (fun ω ↦ (τ ω : WithTop (Set.Icc (0 : ℝ) 1)))).Countable := by
    refine (hfin.image WithTop.some).countable.mono ?_
    rintro _ ⟨ω, rfl⟩; exact ⟨τ ω, ⟨ω, rfl⟩, rfl⟩
  exact ℱ.le t _ (hτ.measurableSet_eq_of_countable_range hcnt t)

variable {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ} {P : Measure Ω} {X : Set.Icc (0 : ℝ) 1 → Ω → ℝ}

/-- Uniform integrability over all $\mathcal{F}$-stopping times $\tau : \Omega \to [0, 1]$ implies
`PaperLib.ProbabilityTheory.IsClassD`. -/
theorem isClassD_of_uniformIntegrable_all_stoppingTimes
    (hX : UniformIntegrable
      (fun τ : {τ : Ω → Set.Icc (0 : ℝ) 1 //
          IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop (Set.Icc (0 : ℝ) 1)))} ↦
        stoppedValue X (fun ω ↦ (τ.1 ω : WithTop (Set.Icc (0 : ℝ) 1)))) 1 P) :
    IsClassD ℱ P X := by
  let g : {τ : Ω → Set.Icc (0 : ℝ) 1 //
        IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop (Set.Icc (0 : ℝ) 1))) ∧ (Set.range τ).Finite} →
      {τ : Ω → Set.Icc (0 : ℝ) 1 //
        IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop (Set.Icc (0 : ℝ) 1)))} := fun τ ↦ ⟨τ.1, τ.2.1⟩
  obtain ⟨hunif, hbdd⟩ := hX
  exact ⟨hunif.comp g, (iSup_le fun τ ↦ le_iSup _ (g τ)).trans_lt hbdd⟩

/-- Every uniformly bounded strongly adapted process on a finite measure space is of Class D. -/
theorem isClassD_of_bounded [IsFiniteMeasure P] (hX : StronglyAdapted ℱ X) {C : ℝ}
    (hC : ∀ t ω, |X t ω| ≤ C) : IsClassD ℱ P X := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun τ ↦ (stronglyMeasurable_stoppedValue_of_finite_range hX τ.2.1 τ.2.2).aestronglyMeasurable)
    fun ε _ ↦ ⟨(max C 0 + 1).toNNReal, fun τ ↦ ?_⟩
  have hemp : {ω | ((max C 0 + 1).toNNReal : ℝ≥0) ≤
      ‖stoppedValue X (fun ω' ↦ (τ.1 ω' : WithTop (Set.Icc (0 : ℝ) 1))) ω‖₊} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
      have h1 : ((max C 0 + 1).toNNReal : ℝ) ≤ |X (τ.1 ω) ω| := by
        simpa [stoppedValue, WithTop.untopA, WithTop.untopD_coe] using (NNReal.coe_le_coe.mpr hω)
      rw [Real.coe_toNNReal _ (by positivity)] at h1
      linarith [hC (τ.1 ω) ω, le_max_left C 0]
  rw [hemp, Set.indicator_empty]; simp

/-- Every strongly adapted, pointwise nondecreasing, nonnegative process with integrable terminal
value $X_1$ is of Class D. -/
theorem isClassD_of_monotone_nonneg_integrable (hX : StronglyAdapted ℱ X)
    (hmono : ∀ ω, Monotone (fun t ↦ X t ω)) (hnn : ∀ t ω, 0 ≤ X t ω)
    (hint : Integrable (X 1) P) : IsClassD ℱ P X := by
  have hmem : MemLp (X 1) 1 P := memLp_one_iff_integrable.mpr hint
  have hbound : ∀ τ : {τ : Ω → Set.Icc (0 : ℝ) 1 //
        IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop (Set.Icc (0 : ℝ) 1))) ∧ (Set.range τ).Finite},
      (fun ω ↦ ‖stoppedValue X (fun ω' ↦ (τ.1 ω' : WithTop (Set.Icc (0 : ℝ) 1))) ω‖ₑ) ≤ᵐ[P]
        (fun ω ↦ ‖X 1 ω‖ₑ) := fun τ ↦ ae_of_all P fun ω ↦ by
    simp only [stoppedValue, WithTop.untopA, WithTop.untopD_coe, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (hnn _ ω)]
    exact ENNReal.ofReal_le_ofReal (hmono ω (Subtype.mk_le_mk.mpr (τ.1 ω).2.2))
  refine ⟨(unifIntegrable_const le_rfl ENNReal.one_ne_top hmem).ae_mono
    (fun τ ↦ (stronglyMeasurable_stoppedValue_of_finite_range hX τ.2.1 τ.2.2).aestronglyMeasurable)
    hbound, (iSup_le fun τ ↦ eLpNorm_mono_eNorm_ae
      (stronglyMeasurable_stoppedValue_of_finite_range hX τ.2.1 τ.2.2).aestronglyMeasurable
      (hbound τ)).trans_lt hmem.eLpNorm_lt_top⟩

/-- Uniform small-set integral bound for a Class D process over a finite measure space. -/
theorem IsClassD.exists_pos_forall_setIntegral_lt [IsFiniteMeasure P] (hX : IsClassD ℱ P X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (τ : Ω → Set.Icc (0 : ℝ) 1),
      IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop (Set.Icc (0 : ℝ) 1))) →
      (Set.range τ).Finite → ∀ E : Set Ω, MeasurableSet E → P.real E < δ →
      ∫ ω in E, |stoppedValue X (fun ω' ↦ (τ ω' : WithTop (Set.Icc (0 : ℝ) 1))) ω| ∂P < ε := by
  obtain ⟨δ', hδ'_pos, hδ'⟩ :=
    unifIntegrable_iff.mp hX.1 (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  let δe : ℝ≥0∞ := min δ' 1
  have hδe_ne_top : δe ≠ ⊤ := ((min_le_right δ' 1).trans_lt ENNReal.one_lt_top).ne
  refine ⟨δe.toReal, ENNReal.toReal_pos (lt_min hδ'_pos zero_lt_one).ne' hδe_ne_top,
    fun τ hτ hfin E _ hPE ↦ ?_⟩
  have hPE_le : P E ≤ δ' := (ENNReal.ofReal_toReal (measure_ne_top P E)).symm.trans_le
    ((ENNReal.ofReal_le_ofReal hPE.le).trans
      ((ENNReal.ofReal_toReal hδe_ne_top).trans_le (min_le_left δ' 1)))
  have hint := memLp_one_iff_integrable.mp (hX.memLp ⟨τ, hτ, hfin⟩)
  have hnorm := hδ' ⟨τ, hτ, hfin⟩ E hPE_le
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable.restrict] at hnorm
  have hle : ENNReal.ofReal
      (∫ ω in E, |stoppedValue X (fun ω' ↦ (τ ω' : WithTop (Set.Icc (0 : ℝ) 1))) ω| ∂P) ≤
      ENNReal.ofReal (ε / 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint.abs.integrableOn
      (ae_of_all _ fun _ ↦ abs_nonneg _)]
    simpa only [Real.eNorm_eq_ofReal_abs] using hnorm
  linarith [(ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hle]

/-- Non-vacuity witness for `PaperLib.ProbabilityTheory.IsClassD` on $([0, 1], \mathrm{Leb})$. -/
private theorem exists_nontrivial_isClassD :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω)
      (ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ) (P : Measure Ω) (_ : IsFiniteMeasure P)
      (X : Set.Icc (0 : ℝ) 1 → Ω → ℝ), IsClassD ℱ P X := by
  let mR : MeasurableSpace ℝ := inferInstance
  let ℱ : Filtration (Set.Icc (0 : ℝ) 1) mR := ⟨fun _ ↦ mR, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  refine ⟨ℝ, inferInstance, mR, ℱ, volume.restrict (Set.Icc (0 : ℝ) 1), ⟨by simp⟩,
    fun _ x ↦ (Set.Icc (0 : ℝ) 1).indicator id x, isClassD_of_bounded
      (fun _ ↦ (measurable_id.indicator measurableSet_Icc).stronglyMeasurable) (C := 1)
      fun _ ω ↦ ?_⟩
  by_cases hω : ω ∈ Set.Icc (0 : ℝ) 1
  · simp [Set.indicator_of_mem hω, abs_of_nonneg hω.1, hω.2]
  · simp [Set.indicator_of_notMem hω]

/-- Non-tautology witness for `PaperLib.ProbabilityTheory.IsClassD`: a strongly adapted,
pointwise integrable process on $([0, 1], \mathrm{Leb})$ that fails to be of Class D. -/
private theorem exists_nontrivial_not_isClassD :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω)
      (ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ) (P : Measure Ω) (_ : IsFiniteMeasure P)
      (X : Set.Icc (0 : ℝ) 1 → Ω → ℝ) (_ : StronglyAdapted ℱ X) (_ : ∀ t, Integrable (X t) P),
      ¬ IsClassD ℱ P X := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP_univ : P Set.univ = 1 := by simp [P, Real.volume_Icc]
  let mR : MeasurableSpace ℝ := inferInstance
  let ℱ : Filtration (Set.Icc (0 : ℝ) 1) mR := ⟨fun _ ↦ mR, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let X : Set.Icc (0 : ℝ) 1 → ℝ → ℝ := fun t _ ↦ if t = 1 then 0 else 1 / (1 - t.1)
  refine ⟨ℝ, inferInstance, mR, ℱ, P, ⟨hP_univ ▸ ENNReal.one_lt_top⟩, X,
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ integrable_const _, fun hD ↦ ?_⟩
  obtain ⟨-, hbdd⟩ := hD
  let C : ℝ≥0 := (⨆ τ : {τ : ℝ → Set.Icc (0 : ℝ) 1 //
      IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop (Set.Icc (0 : ℝ) 1))) ∧ (Set.range τ).Finite},
    eLpNorm (stoppedValue X (fun ω ↦ (τ.1 ω : WithTop (Set.Icc (0 : ℝ) 1)))) 1 P).toNNReal
  have hC : ∀ τ : {τ : ℝ → Set.Icc (0 : ℝ) 1 //
        IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop (Set.Icc (0 : ℝ) 1))) ∧ (Set.range τ).Finite},
      eLpNorm (stoppedValue X (fun ω ↦ (τ.1 ω : WithTop (Set.Icc (0 : ℝ) 1)))) 1 P ≤ C :=
    fun τ ↦ (le_iSup _ τ).trans_eq (ENNReal.coe_toNNReal hbdd.ne).symm
  have hpos : (0 : ℝ) < (C : ℝ) + 2 := by positivity
  let t : Set.Icc (0 : ℝ) 1 := ⟨1 - 1 / ((C : ℝ) + 2),
    by linarith [(div_le_one hpos).mpr (by linarith [C.coe_nonneg] : (1 : ℝ) ≤ (C : ℝ) + 2)],
    by linarith [div_pos one_pos hpos]⟩
  have ht_ne : t ≠ 1 := fun heq ↦ by
    have hval := congrArg Subtype.val heq
    simp only [t, Set.Icc.coe_one] at hval; linarith [div_pos one_pos hpos]
  have hle := hC ⟨fun _ ↦ t, isStoppingTime_const ℱ t,
    (Set.finite_singleton t).subset fun _ ⟨_, hx⟩ ↦ hx.symm⟩
  dsimp only at hle
  have hstop :
      stoppedValue X (fun _ ↦ (t : WithTop (Set.Icc (0 : ℝ) 1))) = fun _ ↦ (C : ℝ) + 2 := by
    ext; simp only [stoppedValue, WithTop.untopA, WithTop.untopD_coe, X]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_ne]; simp [t]
  rw [hstop, eLpNorm_one_eq_lintegral_eNorm stronglyMeasurable_const.aestronglyMeasurable,
    lintegral_const, hP_univ, mul_one, Real.eNorm_eq_ofReal_abs, abs_of_pos hpos] at hle
  have hreal : (C : ℝ) + 2 ≤ (C : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).mp (by simpa [ENNReal.ofReal_coe_nnreal] using hle)
  linarith

end ClassD

section PartitionCompensator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Left endpoint $t_j \in [0, 1]$ of the $j$-th subinterval of $P \subseteq [0, 1]$. -/
noncomputable def partitionNodeLeft (P : Finset (Set.Icc (0 : ℝ) 1))
    (j : Fin (P.card - 1)) : Set.Icc (0 : ℝ) 1 := P.orderEmbOfFin rfl ⟨j.1, by omega⟩

/-- Evaluation of `PaperLib.ProbabilityTheory.partitionNodeLeft` via `Finset.orderEmbOfFin`. -/
@[grind =] lemma partitionNodeLeft_apply (P : Finset (Set.Icc (0 : ℝ) 1))
    (j : Fin (P.card - 1)) : partitionNodeLeft P j = P.orderEmbOfFin rfl ⟨j.1, by omega⟩ := by rfl

/-- Right endpoint $t_{j+1} \in [0, 1]$ of the $j$-th subinterval of $P \subseteq [0, 1]$. -/
noncomputable def partitionNodeRight (P : Finset (Set.Icc (0 : ℝ) 1))
    (j : Fin (P.card - 1)) : Set.Icc (0 : ℝ) 1 := P.orderEmbOfFin rfl ⟨j.1 + 1, by omega⟩

/-- Evaluation of `PaperLib.ProbabilityTheory.partitionNodeRight` via `Finset.orderEmbOfFin`. -/
@[grind =] lemma partitionNodeRight_apply (P : Finset (Set.Icc (0 : ℝ) 1))
    (j : Fin (P.card - 1)) :
    partitionNodeRight P j = P.orderEmbOfFin rfl ⟨j.1 + 1, by omega⟩ := by rfl

/-- Strict order $t_j < t_{j+1}$ between consecutive sorted nodes of $P \subseteq [0, 1]$. -/
theorem partitionNodeLeft_lt_right (P : Finset (Set.Icc (0 : ℝ) 1)) (j : Fin (P.card - 1)) :
    partitionNodeLeft P j < partitionNodeRight P j :=
  (P.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))

private lemma orderEmbOfFin_zero_eq_zero {P : Finset (Set.Icc (0 : ℝ) 1)}
    (h0 : (0 : Set.Icc (0 : ℝ) 1) ∈ P) (hpos : 0 < P.card) : P.orderEmbOfFin rfl ⟨0, hpos⟩ = 0 := by
  obtain ⟨k0, hk0⟩ : (0 : Set.Icc (0 : ℝ) 1) ∈ Set.range (P.orderEmbOfFin rfl) :=
    P.range_orderEmbOfFin rfl ▸ h0
  exact le_antisymm (hk0 ▸ (P.orderEmbOfFin rfl).monotone (Nat.zero_le _))
    (Subtype.mk_le_mk.mpr (P.orderEmbOfFin rfl ⟨0, hpos⟩).2.1)

private lemma orderEmbOfFin_last_eq_one {P : Finset (Set.Icc (0 : ℝ) 1)}
    (h1 : (1 : Set.Icc (0 : ℝ) 1) ∈ P) (hpos : 0 < P.card) :
    P.orderEmbOfFin rfl ⟨P.card - 1, by omega⟩ = 1 := by
  obtain ⟨k1, hk1⟩ : (1 : Set.Icc (0 : ℝ) 1) ∈ Set.range (P.orderEmbOfFin rfl) :=
    P.range_orderEmbOfFin rfl ▸ h1
  exact le_antisymm (Subtype.mk_le_mk.mpr (P.orderEmbOfFin rfl ⟨P.card - 1, by omega⟩).2.2)
    (hk1 ▸ (P.orderEmbOfFin rfl).monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega)))

private lemma sum_filter_ge_sub_eq {P : Finset (Set.Icc (0 : ℝ) 1)} (f : Set.Icc (0 : ℝ) 1 → ℝ)
    (k : Fin P.card) :
    (∑ j : Fin (P.card - 1),
      if k.1 ≤ j.1 then f (partitionNodeRight P j) - f (partitionNodeLeft P j) else 0) =
      f (P.orderEmbOfFin rfl ⟨P.card - 1, Nat.sub_lt (Fin.pos k) one_pos⟩) -
        f (P.orderEmbOfFin rfl k) := by
  have hk_lt : k.1 < P.card := k.2
  have hlast_lt : P.card - 1 < P.card := by omega
  let g : ℕ → ℝ := fun n ↦ if hn : n < P.card then f (P.orderEmbOfFin rfl ⟨n, hn⟩) else 0
  have hstep : ∀ j : Fin (P.card - 1),
      f (partitionNodeRight P j) - f (partitionNodeLeft P j) = g (j.1 + 1) - g j.1 := fun j ↦ by
    simp only [g, partitionNodeRight_apply, partitionNodeLeft_apply,
      dite_eq_left_of_eq_true (eq_true (show j.1 + 1 < P.card by omega)),
      dite_eq_left_of_eq_true (eq_true (show j.1 < P.card by omega))]
  simp_rw [hstep]
  rw [← Finset.sum_filter, Finset.sum_nbij (t := Finset.Ico k.1 (P.card - 1))
      (g := fun m ↦ g (m + 1) - g m) (fun j ↦ j.1)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
      (fun _ _ ↦ rfl),
    Finset.sum_Ico_eq_sub _ (show k.1 ≤ P.card - 1 by omega), Finset.sum_range_sub,
    Finset.sum_range_sub]
  simp only [g, dite_eq_left_of_eq_true (eq_true hlast_lt), dite_eq_left_of_eq_true (eq_true hk_lt)]
  ring

variable (ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ) (μ : Measure Ω)
  (X : Set.Icc (0 : ℝ) 1 → Ω → ℝ) (P : Finset (Set.Icc (0 : ℝ) 1))

/-- The $j$-th nonnegative predictable compensator increment
$\max(0, \mathbb{E}[X_{t_{j+1}} - X_{t_j} \mid \mathcal{F}_{t_j}])$ along $P \subseteq [0, 1]$. -/
noncomputable def partitionCompensatorStep (j : Fin (P.card - 1)) (ω : Ω) : ℝ :=
  max 0 (μ[X (partitionNodeRight P j) - X (partitionNodeLeft P j) | ℱ (partitionNodeLeft P j)] ω)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.partitionCompensatorStep`. -/
@[grind =] lemma partitionCompensatorStep_apply (j : Fin (P.card - 1)) (ω : Ω) :
    partitionCompensatorStep ℱ μ X P j ω =
      max 0 (μ[X (partitionNodeRight P j) - X (partitionNodeLeft P j) |
        ℱ (partitionNodeLeft P j)] ω) := by rfl

/-- Each increment `PaperLib.ProbabilityTheory.partitionCompensatorStep` is pointwise
nonnegative. -/
theorem partitionCompensatorStep_nonneg (j : Fin (P.card - 1)) (ω : Ω) :
    0 ≤ partitionCompensatorStep ℱ μ X P j ω := le_max_left _ _

/-- Each increment `PaperLib.ProbabilityTheory.partitionCompensatorStep` is strongly
$\mathcal{F}_{t_j}$-measurable. -/
theorem stronglyMeasurable_partitionCompensatorStep (j : Fin (P.card - 1)) :
    StronglyMeasurable[ℱ (partitionNodeLeft P j)] (partitionCompensatorStep ℱ μ X P j) :=
  (continuous_const.max continuous_id).comp_stronglyMeasurable stronglyMeasurable_condExp

/-- Each increment `PaperLib.ProbabilityTheory.partitionCompensatorStep` is
$\mu$-integrable. -/
theorem integrable_partitionCompensatorStep (j : Fin (P.card - 1)) :
    Integrable (partitionCompensatorStep ℱ μ X P j) μ :=
  (integrable_zero Ω ℝ μ).sup integrable_condExp

/-- The finite-partition discrete compensator
$A^P_t(\omega) = \sum_{t_{j+1} \le t} \max(0, \mathbb{E}[X_{t_{j+1}} - X_{t_j} \mid
\mathcal{F}_{t_j}](\omega))$ over $P \subseteq [0, 1]$. -/
noncomputable def partitionCompensator (t : Set.Icc (0 : ℝ) 1) (ω : Ω) : ℝ :=
  ∑ j : Fin (P.card - 1),
    if partitionNodeRight P j ≤ t then partitionCompensatorStep ℱ μ X P j ω else 0

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.partitionCompensator`. -/
@[grind =] lemma partitionCompensator_apply (t : Set.Icc (0 : ℝ) 1) (ω : Ω) :
    partitionCompensator ℱ μ X P t ω = ∑ j : Fin (P.card - 1),
      if partitionNodeRight P j ≤ t then partitionCompensatorStep ℱ μ X P j ω else 0 := by rfl

/-- `PaperLib.ProbabilityTheory.partitionCompensator` is pointwise nonnegative. -/
theorem partitionCompensator_nonneg (t : Set.Icc (0 : ℝ) 1) (ω : Ω) :
    0 ≤ partitionCompensator ℱ μ X P t ω :=
  Finset.sum_nonneg fun j _ ↦ by
    split_ifs; · exact partitionCompensatorStep_nonneg ℱ μ X P j ω
    · exact le_rfl

/-- `PaperLib.ProbabilityTheory.partitionCompensator` vanishes identically at $t = 0$. -/
@[grind =] theorem partitionCompensator_zero (ω : Ω) :
    partitionCompensator ℱ μ X P 0 ω = 0 :=
  Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hle ↦
    absurd ((Subtype.mk_le_mk.mpr (partitionNodeLeft P j).2.1).trans_lt
      (partitionNodeLeft_lt_right P j)) (not_lt_of_ge hle)

/-- `PaperLib.ProbabilityTheory.partitionCompensator` is pointwise nondecreasing in
$t \in [0, 1]$. -/
theorem partitionCompensator_mono {s t : Set.Icc (0 : ℝ) 1} (hst : s ≤ t) (ω : Ω) :
    partitionCompensator ℱ μ X P s ω ≤ partitionCompensator ℱ μ X P t ω :=
  Finset.sum_le_sum fun j _ ↦ by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hst) h2
    · exact partitionCompensatorStep_nonneg ℱ μ X P j ω
    · exact le_rfl

/-- At each time $t \in [0, 1]$, `PaperLib.ProbabilityTheory.partitionCompensator` is strongly
$\mathcal{F}_t$-measurable. -/
theorem stronglyMeasurable_partitionCompensator (t : Set.Icc (0 : ℝ) 1) :
    StronglyMeasurable[ℱ t] (partitionCompensator ℱ μ X P t) := by
  refine Finset.stronglyMeasurable_fun_sum (M := ℝ) (m := ℱ t) _ fun j _ ↦ ?_
  by_cases hle : partitionNodeRight P j ≤ t
  · simp only [hle, ite_true]
    exact (stronglyMeasurable_partitionCompensatorStep ℱ μ X P j).mono
      (ℱ.mono ((partitionNodeLeft_lt_right P j).le.trans hle))
  · simp only [hle, ite_false]; exact stronglyMeasurable_const

private lemma stronglyMeasurable_partitionCompensator_rightNode (j : Fin (P.card - 1)) :
    StronglyMeasurable[ℱ (partitionNodeLeft P j)]
      (partitionCompensator ℱ μ X P (partitionNodeRight P j)) := by
  refine Finset.stronglyMeasurable_fun_sum (M := ℝ) (m := ℱ (partitionNodeLeft P j)) _ fun j' _ ↦ ?_
  by_cases hle : partitionNodeRight P j' ≤ partitionNodeRight P j
  · simp only [hle, ite_true]
    have hj'le : j'.1 ≤ j.1 := Nat.succ_le_succ_iff.mp
      (Fin.le_iff_val_le_val.mp ((P.orderEmbOfFin rfl).le_iff_le.mp hle))
    exact (stronglyMeasurable_partitionCompensatorStep ℱ μ X P j').mono
      (ℱ.mono ((P.orderEmbOfFin rfl).monotone (Fin.le_iff_val_le_val.mpr hj'le)))
  · simp only [hle, ite_false]; exact stronglyMeasurable_const

/-- At each time $t \in [0, 1]$, `PaperLib.ProbabilityTheory.partitionCompensator` is
measurable on $(\Omega, m_\Omega)$. -/
theorem measurable_partitionCompensator (t : Set.Icc (0 : ℝ) 1) :
    Measurable (partitionCompensator ℱ μ X P t) :=
  ((stronglyMeasurable_partitionCompensator ℱ μ X P t).mono (ℱ.le t)).measurable

/-- At each time $t \in [0, 1]$, `PaperLib.ProbabilityTheory.partitionCompensator` is
$\mu$-integrable. -/
theorem integrable_partitionCompensator (t : Set.Icc (0 : ℝ) 1) :
    Integrable (partitionCompensator ℱ μ X P t) μ := by
  refine integrable_finsetSum _ fun j _ ↦ ?_
  by_cases hle : partitionNodeRight P j ≤ t
  · simpa only [hle, ite_true] using integrable_partitionCompensatorStep ℱ μ X P j
  · simp only [hle, ite_false]; exact integrable_zero Ω ℝ μ

private lemma measurableSet_predictable_Ici_prod {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ}
    {t₀ t₁ : Set.Icc (0 : ℝ) 1} (hlt : t₀ < t₁) {A : Set Ω} (hA : MeasurableSet[ℱ t₀] A) :
    MeasurableSet[ℱ.predictable] (Set.Ici t₁ ×ˢ A) := by
  have hdiff : 0 < t₁.1 - t₀.1 := sub_pos.mpr hlt
  let s : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨t₁.1 - (t₁.1 - t₀.1) / ((n : ℝ) + 2),
      by linarith [t₀.2.1, div_le_self hdiff.le (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith)],
      by linarith [t₁.2.2, div_pos hdiff (by positivity : (0 : ℝ) < n + 2)]⟩
  have hs_ge : ∀ n, t₀ ≤ s n := fun n ↦ Subtype.mk_le_mk.mpr <| by
    linarith [div_le_self hdiff.le (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith)]
  have hs_lt : ∀ n, s n < t₁ := fun n ↦ Subtype.mk_lt_mk.mpr <| by
    linarith [div_pos hdiff (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have hIci : Set.Ici t₁ ×ˢ A = ⋂ n : ℕ, Set.Ioi (s n) ×ˢ A := by
    ext ⟨t, ω⟩
    simp only [Set.mem_prod, Set.mem_Ici, Set.mem_iInter, Set.mem_Ioi]
    refine ⟨fun ⟨ht, hω⟩ n ↦ ⟨(hs_lt n).trans_le ht, hω⟩, fun h ↦ ⟨?_, (h 0).2⟩⟩
    by_contra hnot
    have ht_lt : t.1 < t₁.1 := lt_of_not_ge hnot
    obtain ⟨N, hN⟩ := exists_nat_gt ((t₁.1 - t₀.1) / (t₁.1 - t.1))
    have hstep : (t₁.1 - t₀.1) / ((N : ℝ) + 2) < t₁.1 - t.1 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
      nlinarith [(div_lt_iff₀ (sub_pos.mpr ht_lt)).mp hN, sub_pos.mpr ht_lt]
    exact not_lt_of_ge (show t.1 ≤ (s N).1 by dsimp only [s]; linarith) (h N).1
  rw [hIci]
  exact MeasurableSet.iInter fun n ↦ measurableSet_predictable_Ioi_prod (ℱ.mono (hs_ge n) _ hA)

/-- Every finite-partition discrete compensator
`PaperLib.ProbabilityTheory.partitionCompensator` is strongly predictable with respect to
$\mathcal{F}$. -/
theorem isStronglyPredictable_partitionCompensator :
    IsStronglyPredictable ℱ (partitionCompensator ℱ μ X P) := by
  change StronglyMeasurable[ℱ.predictable] (fun p : Set.Icc (0 : ℝ) 1 × Ω ↦
    ∑ j : Fin (P.card - 1),
      if partitionNodeRight P j ≤ p.1 then partitionCompensatorStep ℱ μ X P j p.2 else 0)
  refine Finset.stronglyMeasurable_fun_sum (M := ℝ) (m := ℱ.predictable) _ fun j _ ↦
    Measurable.stronglyMeasurable (mα := ℱ.predictable) fun B hB ↦ ?_
  have h1 := measurableSet_predictable_Ici_prod (partitionNodeLeft_lt_right P j)
    ((stronglyMeasurable_partitionCompensatorStep ℱ μ X P j).measurable hB)
  by_cases h0B : (0 : ℝ) ∈ B
  · convert h1.union (measurableSet_predictable_Ici_prod (partitionNodeLeft_lt_right P j)
      (@MeasurableSet.univ _ (ℱ (partitionNodeLeft P j)))).compl using 1
    ext ⟨t, ω⟩; by_cases ht : partitionNodeRight P j ≤ t
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_Ici, Set.mem_compl_iff,
        Set.mem_univ, and_true, ht, ite_true, true_and, not_true_eq_false, or_false]
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_Ici, Set.mem_compl_iff,
        Set.mem_univ, and_true, ht, ite_false, false_and, not_false_eq_true, or_true, h0B]
  · convert h1 using 1
    ext ⟨t, ω⟩; by_cases ht : partitionNodeRight P j ≤ t
    · simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ici, ht, ite_true, true_and]
    · simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ici, ht, ite_false, false_and, h0B]

private lemma partitionCompensator_one_sub_eq_sum {t : Set.Icc (0 : ℝ) 1} {k : Fin P.card}
    (hk : P.orderEmbOfFin rfl k = t) (ω : Ω) :
    partitionCompensator ℱ μ X P 1 ω - partitionCompensator ℱ μ X P t ω =
      ∑ j : Fin (P.card - 1), if k.1 ≤ j.1 then partitionCompensatorStep ℱ μ X P j ω else 0 := by
  simp only [partitionCompensator_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : partitionNodeRight P j ≤ t ↔ ¬ k.1 ≤ j.1 := by
    rw [← hk, partitionNodeRight_apply, (P.orderEmbOfFin rfl).le_iff_le, Fin.le_iff_val_le_val]
    dsimp only; omega
  have hle1 : partitionNodeRight P j ≤ 1 := Subtype.mk_le_mk.mpr (partitionNodeRight P j).2.2
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hle1 h]
  by_cases hkj : k.1 ≤ j.1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hkj (hiff.mp h), sub_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd hkj h]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hkj) h, sub_self,
      ite_eq_right_iff.mpr fun h ↦ absurd h hkj]

end PartitionCompensator

section PartitionCompensatorSubmartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ}
  {μ : Measure Ω} {X : Set.Icc (0 : ℝ) 1 → Ω → ℝ}

/-- For a submartingale $X$, each compensator step agrees $\mu$-a.e. with the conditional increment
$\mathbb{E}[X_{t_{j+1}} - X_{t_j} \mid \mathcal{F}_{t_j}]$. -/
theorem partitionCompensatorStep_ae_eq (hX : Submartingale X ℱ μ)
    (P : Finset (Set.Icc (0 : ℝ) 1)) (j : Fin (P.card - 1)) :
    partitionCompensatorStep ℱ μ X P j =ᵐ[μ]
      μ[X (partitionNodeRight P j) - X (partitionNodeLeft P j) | ℱ (partitionNodeLeft P j)] := by
  filter_upwards [hX.condExp_sub_nonneg (partitionNodeLeft_lt_right P j).le] with ω hω
  exact max_eq_right hω

/-- For a submartingale $X$ on a finite measure space and any $P \subseteq [0, 1]$ containing $0$
and $1$, $\mathbb{E}[A^P_1] = \mathbb{E}[X_1 - X_0]$. -/
theorem integral_partitionCompensator_one [IsFiniteMeasure μ] (hX : Submartingale X ℱ μ)
    {P : Finset (Set.Icc (0 : ℝ) 1)} (h0 : (0 : Set.Icc (0 : ℝ) 1) ∈ P)
    (h1 : (1 : Set.Icc (0 : ℝ) 1) ∈ P) :
    ∫ ω, partitionCompensator ℱ μ X P 1 ω ∂μ = ∫ ω, (X 1 ω - X 0 ω) ∂μ := by
  have hpos : 0 < P.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hsum_eq : partitionCompensator ℱ μ X P 1 = fun ω ↦
      ∑ j : Fin (P.card - 1), partitionCompensatorStep ℱ μ X P j ω := funext fun _ ↦
    Finset.sum_congr rfl fun j _ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Subtype.mk_le_mk.mpr (partitionNodeRight P j).2.2) h
  rw [hsum_eq, integral_finsetSum _ fun j _ ↦ integrable_partitionCompensatorStep ℱ μ X P j]
  have hstep : ∀ j : Fin (P.card - 1), ∫ ω, partitionCompensatorStep ℱ μ X P j ω ∂μ =
      ∫ ω, X (partitionNodeRight P j) ω ∂μ - ∫ ω, X (partitionNodeLeft P j) ω ∂μ := fun j ↦ by
    rw [integral_congr_ae (partitionCompensatorStep_ae_eq hX P j), integral_condExp (ℱ.le _)]
    exact integral_sub (hX.integrable _) (hX.integrable _)
  simp_rw [hstep]
  have htelesc := sum_filter_ge_sub_eq (P := P) (fun t ↦ ∫ ω, X t ω ∂μ) ⟨0, hpos⟩
  simp only [Nat.zero_le, ite_true] at htelesc
  rw [htelesc, orderEmbOfFin_zero_eq_zero h0 hpos, orderEmbOfFin_last_eq_one h1 hpos,
    integral_sub (hX.integrable 1) (hX.integrable 0)]

/-- At every partition node $t \in P$ (when $0, 1 \in P$), the discrete compensator satisfies
$A^P_t = X_t - \mathbb{E}[X_1 - A^P_1 \mid \mathcal{F}_t]$ $\mu$-almost everywhere. -/
theorem partitionCompensator_ae_eq_sub_condExp [IsFiniteMeasure μ] (hX : Submartingale X ℱ μ)
    {P : Finset (Set.Icc (0 : ℝ) 1)} (h0 : (0 : Set.Icc (0 : ℝ) 1) ∈ P)
    (h1 : (1 : Set.Icc (0 : ℝ) 1) ∈ P) {t : Set.Icc (0 : ℝ) 1} (ht : t ∈ P) :
    partitionCompensator ℱ μ X P t =ᵐ[μ]
      fun ω ↦ X t ω - μ[X 1 - partitionCompensator ℱ μ X P 1 | ℱ t] ω := by
  have hpos : 0 < P.card := Finset.card_pos.mpr ⟨0, h0⟩
  obtain ⟨k, hk⟩ : t ∈ Set.range (P.orderEmbOfFin rfl) := P.range_orderEmbOfFin rfl ▸ ht
  have hA_diff : partitionCompensator ℱ μ X P 1 - partitionCompensator ℱ μ X P t =
      ∑ j : Fin (P.card - 1), if k.1 ≤ j.1 then partitionCompensatorStep ℱ μ X P j else 0 :=
    funext fun ω ↦ (partitionCompensator_one_sub_eq_sum ℱ μ X P hk ω).trans <| by
      rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
  have hX_diff : X 1 - X t = ∑ j : Fin (P.card - 1),
      if k.1 ≤ j.1 then X (partitionNodeRight P j) - X (partitionNodeLeft P j) else 0 := by
    ext ω; simp only [Pi.sub_apply, Finset.sum_apply]
    have htele := sum_filter_ge_sub_eq (P := P) (fun s ↦ X s ω) k
    rw [orderEmbOfFin_last_eq_one h1 hpos, hk] at htele
    rw [← htele]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
  have hcond_eq : μ[partitionCompensator ℱ μ X P 1 - partitionCompensator ℱ μ X P t | ℱ t] =ᵐ[μ]
      μ[X 1 - X t | ℱ t] := by
    rw [hA_diff, hX_diff]
    refine (condExp_finsetSum (fun j _ ↦ by
      split_ifs; · exact integrable_partitionCompensatorStep ℱ μ X P j
      · exact integrable_zero Ω ℝ μ) _).trans (EventuallyEq.trans ?_
        (condExp_finsetSum (fun j _ ↦ by
          split_ifs; · exact (hX.integrable _).sub (hX.integrable _)
          · exact integrable_zero Ω ℝ μ) _).symm)
    have hstep : ∀ j : Fin (P.card - 1),
        μ[if k.1 ≤ j.1 then partitionCompensatorStep ℱ μ X P j else 0 | ℱ t] =ᵐ[μ]
          μ[if k.1 ≤ j.1 then X (partitionNodeRight P j) - X (partitionNodeLeft P j) else 0 |
            ℱ t] := fun j ↦ by
      by_cases hkj : k.1 ≤ j.1
      · simp only [hkj, ite_true]
        exact (condExp_congr_ae (partitionCompensatorStep_ae_eq hX P j)).trans
          (condExp_condExp_of_le (ℱ.mono (hk ▸ (P.orderEmbOfFin rfl).monotone
            (Fin.le_iff_val_le_val.mpr hkj))) (ℱ.le _))
      · simp only [hkj, ite_false]; rfl
    filter_upwards [ae_all_iff.mpr hstep] with ω hω
    simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ hω j
  have hAt := condExp_of_stronglyMeasurable (ℱ.le t)
    (stronglyMeasurable_partitionCompensator ℱ μ X P t) (integrable_partitionCompensator ℱ μ X P t)
  have hXt := condExp_of_stronglyMeasurable (ℱ.le t) (hX.stronglyMeasurable t) (hX.integrable t)
  filter_upwards [hcond_eq,
    condExp_sub (integrable_partitionCompensator ℱ μ X P 1)
      (integrable_partitionCompensator ℱ μ X P t) (ℱ t),
    condExp_sub (hX.integrable 1) (hX.integrable t) (ℱ t),
    condExp_sub (hX.integrable 1) (integrable_partitionCompensator ℱ μ X P 1) (ℱ t)]
    with ω hceq h1ω h2ω h3ω
  simp only [Pi.sub_apply, hAt, hXt] at hceq h1ω h2ω h3ω; linarith

/-- Adding a martingale leaves `PaperLib.ProbabilityTheory.partitionCompensator`
invariant $\mu$-a.e. -/
theorem partitionCompensator_congr_martingale {A' M' : Set.Icc (0 : ℝ) 1 → Ω → ℝ}
    (hX : X = fun t ω ↦ A' t ω + M' t ω) (hM : Martingale M' ℱ μ)
    (hA' : ∀ t, Integrable (A' t) μ) (P : Finset (Set.Icc (0 : ℝ) 1)) (t : Set.Icc (0 : ℝ) 1) :
    partitionCompensator ℱ μ X P t =ᵐ[μ] partitionCompensator ℱ μ A' P t := by
  have hstep : ∀ j : Fin (P.card - 1),
      partitionCompensatorStep ℱ μ X P j =ᵐ[μ] partitionCompensatorStep ℱ μ A' P j := fun j ↦ by
    let l := partitionNodeLeft P j; let r := partitionNodeRight P j
    have hsub : X r - X l = (A' r - A' l) + (M' r - M' l) := by
      ext ω; simp only [hX, Pi.sub_apply, Pi.add_apply]; ring
    have hce : μ[X r - X l | ℱ l] =ᵐ[μ] μ[A' r - A' l | ℱ l] := by
      rw [hsub]
      filter_upwards [condExp_add ((hA' r).sub (hA' l)) ((hM.integrable r).sub (hM.integrable l))
          (ℱ l), condExp_sub (hM.integrable r) (hM.integrable l) (ℱ l),
        hM.condExp_ae_eq (partitionNodeLeft_lt_right P j).le, hM.condExp_ae_eq (le_refl l)]
        with ω hadd hsubω h1ω h2ω
      simp only [Pi.add_apply, Pi.sub_apply] at hadd hsubω; linarith
    filter_upwards [hce] with ω hω
    simp only [partitionCompensatorStep_apply, l, r, hω]
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases hle : partitionNodeRight P j ≤ t
    · simp only [hle, ite_true, hω j]
    · simp only [hle, ite_false]

end PartitionCompensatorSubmartingale

section RaoUniformIntegrability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

section RaoDefs

variable (ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ) (μ : Measure Ω)
  (X : Set.Icc (0 : ℝ) 1 → Ω → ℝ) (P : Finset (Set.Icc (0 : ℝ) 1))
  (h0 : (0 : Set.Icc (0 : ℝ) 1) ∈ P)

/-- Rao's discrete stopping time $\tau_k(\omega) = \max\{t \in P : t = 0 \lor A^P_t(\omega) \le k\}$
over a finite partition $P \subseteq [0, 1]$ containing $0$ and threshold $k \in \mathbb{R}$. -/
noncomputable def raoStoppingTime (k : ℝ) (ω : Ω) : Set.Icc (0 : ℝ) 1 :=
  (P.filter fun t ↦ t = 0 ∨ partitionCompensator ℱ μ X P t ω ≤ k).max'
    ⟨0, Finset.mem_filter.mpr ⟨h0, Or.inl rfl⟩⟩

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.raoStoppingTime`. -/
@[grind =] lemma raoStoppingTime_apply (k : ℝ) (ω : Ω) : raoStoppingTime ℱ μ X P h0 k ω =
    (P.filter fun t ↦ t = 0 ∨ partitionCompensator ℱ μ X P t ω ≤ k).max'
      ⟨0, Finset.mem_filter.mpr ⟨h0, Or.inl rfl⟩⟩ := by rfl

/-- Every value of `PaperLib.ProbabilityTheory.raoStoppingTime` lies in $P$. -/
theorem raoStoppingTime_mem (k : ℝ) (ω : Ω) : raoStoppingTime ℱ μ X P h0 k ω ∈ P :=
  (Finset.mem_filter.mp (Finset.max'_mem
    (P.filter fun t ↦ t = 0 ∨ partitionCompensator ℱ μ X P t ω ≤ k)
    ⟨0, Finset.mem_filter.mpr ⟨h0, Or.inl rfl⟩⟩)).1

/-- For $k \ge 0$, the discrete compensator at `PaperLib.ProbabilityTheory.raoStoppingTime`
is at most $k$. -/
theorem partitionCompensator_raoStoppingTime_le {k : ℝ} (hk : 0 ≤ k) (ω : Ω) :
    partitionCompensator ℱ μ X P (raoStoppingTime ℱ μ X P h0 k ω) ω ≤ k := by
  rcases (Finset.mem_filter.mp (Finset.max'_mem
      (P.filter fun t ↦ t = 0 ∨ partitionCompensator ℱ μ X P t ω ≤ k)
      ⟨0, Finset.mem_filter.mpr ⟨h0, Or.inl rfl⟩⟩)).2 with hzero | hle
  · rw [raoStoppingTime_apply, hzero, partitionCompensator_zero]; exact hk
  · exact hle

/-- `PaperLib.ProbabilityTheory.raoStoppingTime` is an $\mathcal{F}$-stopping time. -/
theorem isStoppingTime_raoStoppingTime (k : ℝ) :
    IsStoppingTime ℱ (fun ω ↦ (raoStoppingTime ℱ μ X P h0 k ω : WithTop (Set.Icc (0 : ℝ) 1))) := by
  intro s
  have hpos : 0 < P.card := Finset.card_pos.mpr ⟨0, h0⟩
  let S : Finset (Fin P.card) := Finset.univ.filter (fun m ↦ P.orderEmbOfFin rfl m ≤ s)
  have hS_ne : S.Nonempty := ⟨⟨0, hpos⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (orderEmbOfFin_zero_eq_zero h0 hpos).symm ▸ Subtype.mk_le_mk.mpr s.2.1⟩⟩
  let m₀ : Fin P.card := S.max' hS_ne
  have hm₀_le : P.orderEmbOfFin rfl m₀ ≤ s := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  by_cases hlast : m₀.1 = P.card - 1
  · suffices {ω | (raoStoppingTime ℱ μ X P h0 k ω : WithTop (Set.Icc (0 : ℝ) 1)) ≤ s} = Set.univ by
      rw [this]; exact @MeasurableSet.univ _ (ℱ s)
    refine Set.eq_univ_of_forall fun ω ↦ WithTop.coe_le_coe.mpr <| by
      obtain ⟨m, hm⟩ : raoStoppingTime ℱ μ X P h0 k ω ∈ Set.range (P.orderEmbOfFin rfl) :=
        P.range_orderEmbOfFin rfl ▸ raoStoppingTime_mem ℱ μ X P h0 k ω
      rw [← hm]
      exact ((P.orderEmbOfFin rfl).monotone (Fin.le_iff_val_le_val.mpr (by omega))).trans hm₀_le
  · let j : Fin (P.card - 1) := ⟨m₀.1, by omega⟩
    have hnext_gt : s < partitionNodeRight P j := by
      by_contra hnot
      have hle := Fin.le_iff_val_le_val.mp (Finset.le_max' S ⟨m₀.1 + 1, by omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hnot⟩))
      dsimp only at hle; omega
    have hset : {ω | (raoStoppingTime ℱ μ X P h0 k ω : WithTop (Set.Icc (0 : ℝ) 1)) ≤ s} =
        {ω | k < partitionCompensator ℱ μ X P (partitionNodeRight P j) ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe]
      refine ⟨fun hτs ↦ ?_, fun hgt ↦ Finset.max'_le _ _ _ fun t ht ↦ ?_⟩
      · by_contra hle; push Not at hle
        have hrP : partitionNodeRight P j ∈ P :=
          Finset.mem_coe.mp (P.range_orderEmbOfFin rfl ▸ Set.mem_range_self _)
        have hr_le : partitionNodeRight P j ≤ raoStoppingTime ℱ μ X P h0 k ω :=
          Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hrP, Or.inr hle⟩)
        exact not_lt_of_ge (hr_le.trans hτs) hnext_gt
      · obtain ⟨htP, hcond⟩ := Finset.mem_filter.mp ht
        rcases hcond with rfl | hAt_le
        · exact Subtype.mk_le_mk.mpr s.2.1
        · obtain ⟨m, hm⟩ : t ∈ Set.range (P.orderEmbOfFin rfl) := P.range_orderEmbOfFin rfl ▸ htP
          have ht_lt : t < partitionNodeRight P j := by
            by_contra hnot
            exact not_lt_of_ge (hAt_le.trans'
              (partitionCompensator_mono ℱ μ X P (le_of_not_gt hnot) ω)) hgt
          rw [← hm, partitionNodeRight_apply] at ht_lt
          have hm_lt : m.1 < m₀.1 + 1 := Fin.lt_def.mp ((P.orderEmbOfFin rfl).lt_iff_lt.mp ht_lt)
          rw [← hm]
          exact ((P.orderEmbOfFin rfl).monotone (Fin.le_iff_val_le_val.mpr (by omega))).trans hm₀_le
    rw [hset]
    exact ℱ.mono hm₀_le _ (measurableSet_lt measurable_const
      (stronglyMeasurable_partitionCompensator_rightNode ℱ μ X P j).measurable)

/-- `PaperLib.ProbabilityTheory.raoStoppingTime` has finite range contained in $P$. -/
theorem finite_range_raoStoppingTime (k : ℝ) :
    (Set.range (raoStoppingTime ℱ μ X P h0 k)).Finite :=
  P.finite_toSet.subset fun _ ⟨ω, hω⟩ ↦ hω ▸ raoStoppingTime_mem ℱ μ X P h0 k ω

end RaoDefs

variable {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ} {μ : Measure Ω} {X : Set.Icc (0 : ℝ) 1 → Ω → ℝ}

/-- Optional-sampling integral identity for Rao's stopping time:
$\mathbb{E}[A^P_1 - A^P_{\tau_k}] = \mathbb{E}[X_1 - X_{\tau_k}]$. -/
theorem integral_sub_raoStoppingTime_eq [IsFiniteMeasure μ] (hX : Submartingale X ℱ μ)
    {P : Finset (Set.Icc (0 : ℝ) 1)} (h0 : (0 : Set.Icc (0 : ℝ) 1) ∈ P)
    (h1 : (1 : Set.Icc (0 : ℝ) 1) ∈ P) (k : ℝ) :
    ∫ ω, (partitionCompensator ℱ μ X P 1 ω -
        partitionCompensator ℱ μ X P (raoStoppingTime ℱ μ X P h0 k ω) ω) ∂μ =
      ∫ ω, (X 1 ω - stoppedValue X
        (fun ω' ↦ (raoStoppingTime ℱ μ X P h0 k ω' : WithTop (Set.Icc (0 : ℝ) 1))) ω) ∂μ := by
  let τ := raoStoppingTime ℱ μ X P h0 k
  have hτ_st := isStoppingTime_raoStoppingTime ℱ μ X P h0 k
  have hpos : 0 < P.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hind : ∀ (g : Fin (P.card - 1) → Ω → ℝ) (ω : Ω) {m : Fin P.card},
      P.orderEmbOfFin rfl m = τ ω →
      (∑ j : Fin (P.card - 1), if m.1 ≤ j.1 then g j ω else 0) = ∑ j : Fin (P.card - 1),
        ({ω' | (τ ω' : WithTop (Set.Icc (0 : ℝ) 1)) ≤ partitionNodeLeft P j}).indicator (g j) ω :=
    fun g ω {m} hm ↦ Finset.sum_congr rfl fun j _ ↦ by
      have hiff : m.1 ≤ j.1 ↔ τ ω ≤ partitionNodeLeft P j := by
        rw [← hm, partitionNodeLeft_apply, (P.orderEmbOfFin rfl).le_iff_le, Fin.le_iff_val_le_val]
      rw [Set.indicator_apply]; simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe]
      by_cases hle : m.1 ≤ j.1
      · simp only [hle, ite_true, hiff.mp hle]
      · simp only [hle, ite_false, mt hiff.mpr hle]
  have hA_eq : (fun ω ↦ partitionCompensator ℱ μ X P 1 ω - partitionCompensator ℱ μ X P (τ ω) ω) =
      fun ω ↦ ∑ j : Fin (P.card - 1),
        ({ω' | (τ ω' : WithTop (Set.Icc (0 : ℝ) 1)) ≤ partitionNodeLeft P j}).indicator
          (partitionCompensatorStep ℱ μ X P j) ω := funext fun ω ↦ by
    obtain ⟨m, hm⟩ : τ ω ∈ Set.range (P.orderEmbOfFin rfl) :=
      P.range_orderEmbOfFin rfl ▸ raoStoppingTime_mem ℱ μ X P h0 k ω
    exact (partitionCompensator_one_sub_eq_sum ℱ μ X P hm ω).trans (hind _ ω hm)
  have hX_eq : (fun ω ↦ X 1 ω -
        stoppedValue X (fun ω' ↦ (τ ω' : WithTop (Set.Icc (0 : ℝ) 1))) ω) =
      fun ω ↦ ∑ j : Fin (P.card - 1),
        ({ω' | (τ ω' : WithTop (Set.Icc (0 : ℝ) 1)) ≤ partitionNodeLeft P j}).indicator
          (X (partitionNodeRight P j) - X (partitionNodeLeft P j)) ω := funext fun ω ↦ by
    obtain ⟨m, hm⟩ : τ ω ∈ Set.range (P.orderEmbOfFin rfl) :=
      P.range_orderEmbOfFin rfl ▸ raoStoppingTime_mem ℱ μ X P h0 k ω
    have htele := sum_filter_ge_sub_eq (P := P) (fun s ↦ X s ω) m
    rw [orderEmbOfFin_last_eq_one h1 hpos, hm] at htele
    rw [stoppedValue, WithTop.untopA, WithTop.untopD_coe, ← htele]
    exact hind (fun j ↦ X (partitionNodeRight P j) - X (partitionNodeLeft P j)) ω hm
  rw [hA_eq, hX_eq,
    integral_finsetSum _ fun j _ ↦
      (integrable_partitionCompensatorStep ℱ μ X P j).indicator (ℱ.le _ _ (hτ_st _)),
    integral_finsetSum _ fun j _ ↦
      ((hX.integrable _).sub (hX.integrable _)).indicator (ℱ.le _ _ (hτ_st _))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hEj := hτ_st (partitionNodeLeft P j)
  rw [integral_indicator (ℱ.le _ _ hEj), integral_indicator (ℱ.le _ _ hEj),
    setIntegral_congr_ae (ℱ.le _ _ hEj)
      ((partitionCompensatorStep_ae_eq hX P j).mono fun _ h _ ↦ h),
    setIntegral_condExp (ℱ.le _) ((hX.integrable _).sub (hX.integrable _)) hEj]

/-- Markov tail bound for the terminal discrete compensator $A^P_1$. -/
theorem measureReal_ge_partitionCompensator_one_le [IsFiniteMeasure μ] (hX : Submartingale X ℱ μ)
    {P : Finset (Set.Icc (0 : ℝ) 1)} (h0 : (0 : Set.Icc (0 : ℝ) 1) ∈ P)
    (h1 : (1 : Set.Icc (0 : ℝ) 1) ∈ P) {k : ℝ} (hk : 0 < k) :
    μ.real {ω | k ≤ partitionCompensator ℱ μ X P 1 ω} ≤ (1 / k) * ∫ ω, (X 1 ω - X 0 ω) ∂μ := by
  let S : Set Ω := {ω | k ≤ partitionCompensator ℱ μ X P 1 ω}
  have h1_le : k * μ.real S ≤ ∫ ω in S, partitionCompensator ℱ μ X P 1 ω ∂μ := calc
    k * μ.real S = ∫ _ in S, k ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in S, partitionCompensator ℱ μ X P 1 ω ∂μ := setIntegral_mono_on (integrable_const k)
        (integrable_partitionCompensator ℱ μ X P 1).integrableOn
        (measurableSet_le measurable_const (measurable_partitionCompensator ℱ μ X P 1))
        fun _ hω ↦ hω
  have h2_le := setIntegral_le_integral (s := S) (integrable_partitionCompensator ℱ μ X P 1)
    (ae_of_all _ (partitionCompensator_nonneg ℱ μ X P 1))
  rw [integral_partitionCompensator_one hX h0 h1] at h2_le
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hk]; linarith

/-- Rao's $2k$-tail inequality bounding $\int_{\{A^P_1 \ge 2k\}} A^P_1\,d\mu$ by
$2 \int_{\{A^P_1 \ge k\}} (X_1 - X_{\tau_k})\,d\mu$. -/
theorem rao_setIntegral_partitionCompensator_one_le [IsFiniteMeasure μ] (hX : Submartingale X ℱ μ)
    {P : Finset (Set.Icc (0 : ℝ) 1)} (h0 : (0 : Set.Icc (0 : ℝ) 1) ∈ P)
    (h1 : (1 : Set.Icc (0 : ℝ) 1) ∈ P) {k : ℝ} (hk : 0 < k) :
    ∫ ω in {ω | 2 * k ≤ partitionCompensator ℱ μ X P 1 ω},
        partitionCompensator ℱ μ X P 1 ω ∂μ ≤
      2 * ∫ ω in {ω | k ≤ partitionCompensator ℱ μ X P 1 ω},
        (X 1 ω - stoppedValue X
          (fun ω' ↦ (raoStoppingTime ℱ μ X P h0 k ω' : WithTop (Set.Icc (0 : ℝ) 1))) ω) ∂μ := by
  let τ := raoStoppingTime ℱ μ X P h0 k
  let E2k : Set Ω := {ω | 2 * k ≤ partitionCompensator ℱ μ X P 1 ω}
  let Ek : Set Ω := {ω | k ≤ partitionCompensator ℱ μ X P 1 ω}
  have hAτ_int : Integrable (fun ω ↦ partitionCompensator ℱ μ X P (τ ω) ω) μ := by
    change Integrable
      (stoppedValue (partitionCompensator ℱ μ X P) (fun ω ↦ (τ ω : WithTop (Set.Icc (0 : ℝ) 1)))) μ
    exact integrable_stoppedValue_of_mem_finset (isStoppingTime_raoStoppingTime ℱ μ X P h0 k)
      (fun t ↦ integrable_partitionCompensator ℱ μ X P t)
      fun ω ↦ ⟨τ ω, raoStoppingTime_mem ℱ μ X P h0 k ω, rfl⟩
  have hdiff_int : Integrable
      (fun ω ↦ partitionCompensator ℱ μ X P 1 ω - partitionCompensator ℱ μ X P (τ ω) ω) μ :=
    (integrable_partitionCompensator ℱ μ X P 1).sub hAτ_int
  have h1_le : ∫ ω in E2k, partitionCompensator ℱ μ X P 1 ω ∂μ ≤ 2 * ∫ ω in E2k,
      (partitionCompensator ℱ μ X P 1 ω - partitionCompensator ℱ μ X P (τ ω) ω) ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrable_partitionCompensator ℱ μ X P 1).integrableOn
      (hdiff_int.const_mul 2).integrableOn
      (measurableSet_le measurable_const (measurable_partitionCompensator ℱ μ X P 1)) fun ω hω ↦ ?_
    have h2k : 2 * k ≤ partitionCompensator ℱ μ X P 1 ω := hω
    linarith [partitionCompensator_raoStoppingTime_le ℱ μ X P h0 hk.le ω]
  have h2_le := setIntegral_le_integral (s := E2k) hdiff_int (ae_of_all _ fun ω ↦
    sub_nonneg.mpr (partitionCompensator_mono ℱ μ X P (Subtype.mk_le_mk.mpr (τ ω).2.2) ω))
  have h3_eq : ∫ ω, (X 1 ω -
        stoppedValue X (fun ω' ↦ (τ ω' : WithTop (Set.Icc (0 : ℝ) 1))) ω) ∂μ =
      ∫ ω in Ek, (X 1 ω -
        stoppedValue X (fun ω' ↦ (τ ω' : WithTop (Set.Icc (0 : ℝ) 1))) ω) ∂μ := by
    rw [← integral_indicator
      (measurableSet_le measurable_const (measurable_partitionCompensator ℱ μ X P 1))]
    refine congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂μ) (funext fun ω ↦ ?_)
    by_cases hω : ω ∈ Ek
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω]
      have hτ1 : τ ω = 1 := le_antisymm (Subtype.mk_le_mk.mpr (τ ω).2.2)
        (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨h1, Or.inr (lt_of_not_ge hω).le⟩))
      simp [stoppedValue, WithTop.untopA, hτ1]
  rw [integral_sub_raoStoppingTime_eq hX h0 h1 k, h3_eq] at h2_le; linarith

/-- **Rao's uniform integrability theorem**: for any Class D submartingale $X$ on a finite measure
space, the family $\{A^P_1 : 0, 1 \in P\}$ has uniformly vanishing tails. -/
theorem exists_forall_setIntegral_partitionCompensator_one_lt [IsFiniteMeasure μ]
    (hX : Submartingale X ℱ μ) (hD : IsClassD ℱ μ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ P : Finset (Set.Icc (0 : ℝ) 1),
      (0 : Set.Icc (0 : ℝ) 1) ∈ P → (1 : Set.Icc (0 : ℝ) 1) ∈ P →
      ∫ ω in {ω | 2 * k ≤ partitionCompensator ℱ μ X P 1 ω},
        partitionCompensator ℱ μ X P 1 ω ∂μ < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hD.exists_pos_forall_setIntegral_lt (ε := ε / 4) (by linarith)
  let M : ℝ := ∫ ω, (X 1 ω - X 0 ω) ∂μ
  have hM_nn : 0 ≤ M := by
    rw [show M = ∫ ω, partitionCompensator ℱ μ X {0, 1} 1 ω ∂μ from
      (integral_partitionCompensator_one hX (by simp) (by simp)).symm]
    exact integral_nonneg (partitionCompensator_nonneg ℱ μ X {0, 1} 1)
  let k : ℝ := (M + 1) / δ
  have hk_pos : 0 < k := div_pos (by linarith) hδ_pos
  refine ⟨k, hk_pos, fun P h0 h1 ↦ ?_⟩
  let τ := raoStoppingTime ℱ μ X P h0 k
  let Ek : Set Ω := {ω | k ≤ partitionCompensator ℱ μ X P 1 ω}
  have hEk : MeasurableSet Ek :=
    measurableSet_le measurable_const (measurable_partitionCompensator ℱ μ X P 1)
  have hμEk : μ.real Ek < δ := (measureReal_ge_partitionCompensator_one_le hX h0 h1 hk_pos).trans_lt
    (by
      have hcalc : (1 / k) * M = M * δ / (M + 1) := by
        dsimp only [k]; field_simp [hδ_pos.ne', (show M + 1 ≠ 0 by linarith)]
      rw [hcalc, div_lt_iff₀ (by linarith)]; nlinarith)
  have h1_lt : ∫ ω in Ek, |X 1 ω| ∂μ < ε / 4 := by
    simpa [stoppedValue, WithTop.untopA, WithTop.untopD_coe] using
      hδ (fun _ ↦ 1) (isStoppingTime_const ℱ 1)
        ((Set.finite_singleton 1).subset fun _ ⟨_, hx⟩ ↦ hx.symm) Ek hEk hμEk
  have hτ_lt := hδ τ (isStoppingTime_raoStoppingTime ℱ μ X P h0 k)
    (finite_range_raoStoppingTime ℱ μ X P h0 k) Ek hEk hμEk
  have hτ_int := integrable_stoppedValue_of_mem_finset (isStoppingTime_raoStoppingTime ℱ μ X P h0 k)
    hX.integrable fun ω ↦ ⟨τ ω, raoStoppingTime_mem ℱ μ X P h0 k ω, rfl⟩
  have hbound : ∫ ω in Ek, (X 1 ω -
        stoppedValue X (fun ω' ↦ (τ ω' : WithTop (Set.Icc (0 : ℝ) 1))) ω) ∂μ ≤
      ∫ ω in Ek, |X 1 ω| ∂μ +
        ∫ ω in Ek, |stoppedValue X (fun ω' ↦ (τ ω' : WithTop (Set.Icc (0 : ℝ) 1))) ω| ∂μ := by
    rw [← integral_add (hX.integrable 1).abs.integrableOn hτ_int.abs.integrableOn]
    exact integral_mono ((hX.integrable 1).sub hτ_int).integrableOn
      ((hX.integrable 1).abs.add hτ_int.abs).integrableOn fun ω ↦ by
        linarith [le_abs_self (X 1 ω),
          neg_abs_le (stoppedValue X (fun ω' ↦ (τ ω' : WithTop (Set.Icc (0 : ℝ) 1))) ω)]
  linarith [rao_setIntegral_partitionCompensator_one_le hX h0 h1 hk_pos]

/-- **Rao's uniform integrability theorem** (Mathlib `UniformIntegrable` form): for any Class D
submartingale $X$ on a finite measure space, the family $\{A^P_1 : 0, 1 \in P\}$ is uniformly
integrable in $L^1(\mu)$. -/
theorem uniformIntegrable_partitionCompensator_one [IsFiniteMeasure μ]
    (hX : Submartingale X ℱ μ) (hD : IsClassD ℱ μ X) :
    UniformIntegrable
      (fun P : {P : Finset (Set.Icc (0 : ℝ) 1) //
        (0 : Set.Icc (0 : ℝ) 1) ∈ P ∧ (1 : Set.Icc (0 : ℝ) 1) ∈ P} ↦
        partitionCompensator ℱ μ X P.1 1) 1 μ := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun P ↦ (integrable_partitionCompensator ℱ μ X P.1 1).aestronglyMeasurable) fun ε hε ↦ ?_
  by_cases hε_top : ε = ⊤
  · exact ⟨0, fun _ ↦ hε_top ▸ le_top⟩
  · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    obtain ⟨k, hk_pos, hk⟩ := exists_forall_setIntegral_partitionCompensator_one_lt hX hD hε_pos
    let C : ℝ≥0 := ⟨2 * k, by positivity⟩
    refine ⟨C, fun P ↦ ?_⟩
    have hset : {ω | C ≤ ‖partitionCompensator ℱ μ X P.1 1 ω‖₊} =
        {ω | 2 * k ≤ partitionCompensator ℱ μ X P.1 1 ω} := by
      ext ω
      change C ≤ ‖partitionCompensator ℱ μ X P.1 1 ω‖₊ ↔
        2 * k ≤ partitionCompensator ℱ μ X P.1 1 ω
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg (partitionCompensator_nonneg ℱ μ X P.1 1 ω)]
      rfl
    have hmeas : MeasurableSet {ω | 2 * k ≤ partitionCompensator ℱ μ X P.1 1 ω} :=
      measurableSet_le measurable_const (measurable_partitionCompensator ℱ μ X P.1 1)
    rw [hset, eLpNorm_one_eq_lintegral_eNorm
      ((integrable_partitionCompensator ℱ μ X P.1 1).aestronglyMeasurable.indicator hmeas)]
    simp_rw [eNorm_indicator_eq_indicator_eNorm]
    rw [lintegral_indicator hmeas]
    have hEq : ∫⁻ ω in {ω | 2 * k ≤ partitionCompensator ℱ μ X P.1 1 ω},
          ‖partitionCompensator ℱ μ X P.1 1 ω‖ₑ ∂μ =
        ENNReal.ofReal (∫ ω in {ω | 2 * k ≤ partitionCompensator ℱ μ X P.1 1 ω},
          partitionCompensator ℱ μ X P.1 1 ω ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (integrable_partitionCompensator ℱ μ X P.1 1).integrableOn
        (Eventually.of_forall fun ω ↦ partitionCompensator_nonneg ℱ μ X P.1 1 ω)]
      exact setLIntegral_congr_fun hmeas fun ω _ ↦ by
        rw [Real.eNorm_eq_ofReal (partitionCompensator_nonneg ℱ μ X P.1 1 ω)]
    rw [hEq, ← ENNReal.ofReal_toReal hε_top]
    exact ENNReal.ofReal_le_ofReal (hk P.1 P.2.1 P.2.2).le

/-- S-integrability of the terminal discrete compensator along
`Ultrafilter.hyperfiniteUnitPartitionStage` for any Class D submartingale on a finite measure
space. -/
theorem isSIntegrable_partitionCompensator_one [IsFiniteMeasure μ] (hX : Submartingale X ℱ μ)
    (hD : IsClassD ℱ μ X) :
    PaperLib.Ultrafilter.IsSIntegrable (Ultrafilter.directedUltrafilter (Set.Icc (0 : ℝ) 1)) μ
      (fun i ↦ partitionCompensator ℱ μ X (Ultrafilter.hyperfiniteUnitPartitionStage i) 1) := by
  rw [PaperLib.Ultrafilter.isSIntegrable_iff_internalSetIntegral_lt
    (Ultrafilter.directedUltrafilter (Set.Icc (0 : ℝ) 1))
    (X := fun i ↦ partitionCompensator ℱ μ X (Ultrafilter.hyperfiniteUnitPartitionStage i) 1)
    (Eventually.of_forall fun i ω ↦ partitionCompensator_nonneg ℱ μ X _ 1 ω)
    (Eventually.of_forall fun i ↦ integrable_partitionCompensator ℱ μ X _ 1)]
  intro ε hε
  obtain ⟨k, _, hk⟩ := exists_forall_setIntegral_partitionCompensator_one_lt hX hD hε
  refine ⟨2 * k, ?_⟩
  rw [PaperLib.Ultrafilter.internalSetIntegral_def]
  exact Germ.coe_lt.mpr (Eventually.of_forall fun i ↦
    hk (Ultrafilter.hyperfiniteUnitPartitionStage i)
      (Ultrafilter.zero_mem_hyperfiniteUnitPartitionStage i)
      (Ultrafilter.one_mem_hyperfiniteUnitPartitionStage i))

end RaoUniformIntegrability

end PaperLib.ProbabilityTheory
