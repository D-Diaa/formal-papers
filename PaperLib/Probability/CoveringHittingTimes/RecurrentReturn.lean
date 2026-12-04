module

public import PaperLib.Probability.CoveringHittingTimes.TailBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Return Times, Last Passage Times, and Recurrent Sampling Cover-Time Bounds
Develops forward return times (`returnTime`), backward last passage times (`lastPassageTime`),
maximum residual times (`maxResidTime`), forward cover return times (`coverReturnTime`), recurrent
sampling (`IsRecurrentSampling`), conditional return/cover parameters (`tHit`, `tTarget`, `tCov`),
exponential and polynomial moment bounds, the logarithmic cover-time bound (`tCov_le_mul_logb`),
summed and uniform residual bounds, and periodic/transient witness processes.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Fin.NatCast
namespace MeasureTheory
/-! ### Forward return time `returnTime` -/
section ReturnTime
variable {Ω V : Type*}
/-- Forward return time to `y : V` strictly after `n : ℕ`: `hittingAfter v {y} (n + 1) ω - n`. -/
noncomputable def returnTime (v : ℕ → Ω → V) (n : ℕ) (y : V) (ω : Ω) : ℕ∞ :=
  hittingAfter v {y} (n + 1) ω - WithTop.some n
theorem returnTime_def (v : ℕ → Ω → V) (n : ℕ) (y : V) (ω : Ω) :
    returnTime v n y ω = hittingAfter v {y} (n + 1) ω - WithTop.some n := rfl
@[simp, grind =] theorem coe_add_returnTime_eq_hittingAfter (v : ℕ → Ω → V) (n : ℕ) (y : V)
    (ω : Ω) : (n : ℕ∞) + returnTime v n y ω = hittingAfter v {y} (n + 1) ω := by
  rw [returnTime_def]; cases h : hittingAfter v {y} (n + 1) ω with
  | top => change (n : ℕ∞) + ((⊤ : ℕ∞) - (n : ℕ∞)) = (⊤ : ℕ∞); simp
  | coe t =>
    have := WithTop.coe_le_coe.mp (h ▸ le_hittingAfter (u := v) (s := {y}) (n := n + 1) ω)
    change (n : ℕ∞) + ((t : ℕ∞) - (n : ℕ∞)) = (t : ℕ∞); rw [← ENat.natCast_sub]; norm_cast; omega
@[simp, grind =] theorem returnTime_add_coe_eq_hittingAfter (v : ℕ → Ω → V) (n : ℕ) (y : V)
    (ω : Ω) : returnTime v n y ω + (n : ℕ∞) = hittingAfter v {y} (n + 1) ω :=
  (add_comm _ _).trans (coe_add_returnTime_eq_hittingAfter v n y ω)
theorem one_le_returnTime (v : ℕ → Ω → V) (n : ℕ) (y : V) (ω : Ω) :
    (1 : ℕ∞) ≤ returnTime v n y ω := by
  rw [returnTime_def]; cases h : hittingAfter v {y} (n + 1) ω with
  | top => change (1 : ℕ∞) ≤ (⊤ : ℕ∞) - (n : ℕ∞); simp
  | coe t =>
    have := WithTop.coe_le_coe.mp (h ▸ le_hittingAfter (u := v) (s := {y}) (n := n + 1) ω)
    change (1 : ℕ∞) ≤ (t : ℕ∞) - (n : ℕ∞); rw [← ENat.natCast_sub]; norm_cast; omega
theorem pos_of_returnTime_eq_coe {v : ℕ → Ω → V} {n k : ℕ} {y : V} {ω : Ω}
    (h : returnTime v n y ω = (k : ℕ∞)) : 1 ≤ k :=
  ENat.natCast_le_natCast.mp (h ▸ one_le_returnTime v n y ω)
@[grind =] theorem returnTime_le_coe_iff (v : ℕ → Ω → V) (n k : ℕ) (y : V) (ω : Ω) :
    returnTime v n y ω ≤ (k : ℕ∞) ↔ ∃ j ∈ Set.Icc (n + 1) (n + k), v j ω = y := by
  rw [← ENat.add_le_add_iff_left (ENat.natCast_ne_top n),
    coe_add_returnTime_eq_hittingAfter, ← ENat.natCast_add]
  change hittingAfter v {y} (n + 1) ω ≤ WithTop.some (n + k) ↔ _
  simpa only [Set.mem_singleton_iff] using hittingAfter_le_iff (u := v) (s := {y})
@[grind =] theorem returnTime_lt_coe_iff (v : ℕ → Ω → V) (n k : ℕ) (y : V) (ω : Ω) :
    returnTime v n y ω < (k : ℕ∞) ↔ ∃ j ∈ Set.Ico (n + 1) (n + k), v j ω = y := by
  rw [← ENat.add_lt_add_iff_left (ENat.natCast_ne_top n),
    coe_add_returnTime_eq_hittingAfter, ← ENat.natCast_add]
  change hittingAfter v {y} (n + 1) ω < WithTop.some (n + k) ↔ _
  simpa only [Set.mem_singleton_iff] using hittingAfter_lt_iff (u := v) (s := {y})
@[grind =] theorem coe_le_returnTime_iff (v : ℕ → Ω → V) (n k : ℕ) (y : V) (ω : Ω) :
    (k : ℕ∞) ≤ returnTime v n y ω ↔ ∀ j ∈ Set.Ico (n + 1) (n + k), v j ω ≠ y := by
  rw [← not_lt, returnTime_lt_coe_iff]; push Not; rfl
@[grind =] theorem returnTime_eq_top_iff (v : ℕ → Ω → V) (n : ℕ) (y : V) (ω : Ω) :
    returnTime v n y ω = ⊤ ↔ ∀ j, n + 1 ≤ j → v j ω ≠ y := by
  rw [returnTime_def]; change hittingAfter v {y} (n + 1) ω - WithTop.some n = ⊤ ↔ _
  rw [WithTop.sub_eq_top_iff]; simp [hittingAfter_eq_top_iff]
theorem coe_le_returnTime_add_mul_of_le {v : ℕ → Ω → V} {n k m : ℕ} {y : V} {ω : Ω}
    (h : (((k + 1) * m : ℕ) : ℕ∞) ≤ returnTime v n y ω) :
    ((k * m : ℕ) : ℕ∞) ≤ returnTime v n y ω ∧ (m : ℕ∞) ≤ returnTime v (n + k * m) y ω := by
  simp_rw [coe_le_returnTime_iff] at h ⊢
  refine ⟨fun j hj ↦ h j ⟨hj.1, hj.2.trans_le (Nat.add_le_add_left
    (Nat.mul_le_mul_right m (Nat.le_succ k)) n)⟩, fun j hj ↦ ?_⟩
  simp only [Set.mem_Ico] at hj; exact h j ⟨by omega, by ring_nf at hj ⊢; omega⟩
theorem measurable_returnTime {mΩ : MeasurableSpace Ω} [MeasurableSpace V]
    {v : ℕ → Ω → V} (hv : ∀ k, Measurable (v k)) {y : V} (hy : MeasurableSet ({y} : Set V))
    (n : ℕ) : Measurable (returnTime v n y) :=
  (measurable_of_countable (β := ℕ∞) (fun t : WithTop ℕ ↦ t - WithTop.some n)).comp
    (Adapted.isStoppingTime_hittingAfter (f := Filtration.const ℕ mΩ le_rfl)
      hv hy (n := n + 1)).measurable'
theorem Adapted.measurable_returnTime {mΩ : MeasurableSpace Ω} [MeasurableSpace V]
    {ℱ : Filtration ℕ mΩ} {v : ℕ → Ω → V} (hv : Adapted ℱ v)
    {y : V} (hy : MeasurableSet ({y} : Set V)) (n : ℕ) : Measurable (returnTime v n y) :=
  MeasureTheory.measurable_returnTime (fun k ↦ hv.measurable (i := k)) hy n
theorem Adapted.measurableSet_coe_le_returnTime {mΩ : MeasurableSpace Ω} [MeasurableSpace V]
    {ℱ : Filtration ℕ mΩ} {v : ℕ → Ω → V} (hv : Adapted ℱ v)
    {y : V} (hy : MeasurableSet ({y} : Set V)) (n m : ℕ) :
    MeasurableSet[ℱ (n + m)] {ω | (m : ℕ∞) ≤ returnTime v n y ω} := by
  rw [show {ω | (m : ℕ∞) ≤ returnTime v n y ω} =
      ⋂ j ∈ Set.Ico (n + 1) (n + m), (v j) ⁻¹' ({y} : Set V)ᶜ from by
    ext; simp [coe_le_returnTime_iff, Set.mem_preimage]]
  exact MeasurableSet.biInter (Set.to_countable _) fun j hj ↦ ℱ.mono hj.2.le _ ((hv j) hy.compl)
theorem Adapted.measurableSet_coe_le_returnTime_add_mul {mΩ : MeasurableSpace Ω}
    [MeasurableSpace V] {ℱ : Filtration ℕ mΩ} {v : ℕ → Ω → V} (hv : Adapted ℱ v)
    {y : V} (hy : MeasurableSet ({y} : Set V)) (n j m : ℕ) :
    MeasurableSet[ℱ (n + (j + 1) * m)] {ω | (m : ℕ∞) ≤ returnTime v (n + j * m) y ω} := by
  rw [show n + (j + 1) * m = (n + j * m) + m by ring]
  exact hv.measurableSet_coe_le_returnTime hy (n + j * m) m
end ReturnTime
private lemma measurable_nat_of_le {Ω : Type*} (mΩ : MeasurableSpace Ω) (f : Ω → ℕ)
    (hle : ∀ t : ℕ, MeasurableSet[mΩ] {ω | f ω ≤ t}) : Measurable[mΩ] f := by
  refine @measurable_to_countable' ℕ Ω _ _ mΩ _ fun k ↦ ?_
  by_cases hk0 : k = 0
  · subst hk0; convert hle 0 using 1; ext ω; simp
  · rw [show f ⁻¹' {k} = {ω | f ω ≤ k} \ {ω | f ω ≤ k - 1} from
      Set.ext fun ω ↦ by simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff,
        Set.mem_ofPred_eq]; omega]
    exact (hle k).diff (hle (k - 1))
/-! ### Backward last passage time `lastPassageTime` and dual window exchanges -/
section LastPassageTime
variable {Ω V : Type*}
/-- Backward last passage time to `y` up to `n` (`1` if `n ≥ 1` and unvisited; `0` if `n = 0`). -/
def lastPassageTime [DecidableEq V] (v : ℕ → Ω → V) (n : ℕ) (y : V) (ω : Ω) : ℕ :=
  if n = 0 then 0 else max 1 (((Finset.Icc 1 n).filter (fun j ↦ v j ω = y)).sup id)
theorem lastPassageTime_def [DecidableEq V] (v : ℕ → Ω → V) (n : ℕ) (y : V) (ω : Ω) :
    lastPassageTime v n y ω =
      if n = 0 then 0 else max 1 (((Finset.Icc 1 n).filter (fun j ↦ v j ω = y)).sup id) := rfl
@[simp, grind =] theorem lastPassageTime_zero [DecidableEq V] (v : ℕ → Ω → V) (y : V) (ω : Ω) :
    lastPassageTime v 0 y ω = 0 := by simp [lastPassageTime_def]
theorem one_le_lastPassageTime [DecidableEq V] {v : ℕ → Ω → V} {n : ℕ} (hn : 1 ≤ n)
    (y : V) (ω : Ω) : 1 ≤ lastPassageTime v n y ω := by
  rw [lastPassageTime_def, ite_eq_right (by omega)]; exact le_max_left _ _
theorem lastPassageTime_le [DecidableEq V] (v : ℕ → Ω → V) (n : ℕ) (y : V) (ω : Ω) :
    lastPassageTime v n y ω ≤ n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [lastPassageTime_def, ite_eq_right hn, max_le_iff]
    exact ⟨by omega, Finset.sup_le fun j hj ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2⟩
@[simp, grind =] theorem lastPassageTime_one [DecidableEq V] (v : ℕ → Ω → V) (y : V) (ω : Ω) :
    lastPassageTime v 1 y ω = 1 :=
  le_antisymm (lastPassageTime_le v 1 y ω) (one_le_lastPassageTime le_rfl y ω)
theorem lastPassageTime_eq_self [DecidableEq V] {v : ℕ → Ω → V} {n : ℕ} (hn : 1 ≤ n)
    {y : V} {ω : Ω} (hvy : v n ω = y) : lastPassageTime v n y ω = n :=
  le_antisymm (lastPassageTime_le v n y ω) <| by
    rw [lastPassageTime_def, ite_eq_right (by omega)]
    exact le_max_of_le_right (Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, hvy⟩))
theorem lastPassageTime_eq_pred [DecidableEq V] {v : ℕ → Ω → V} {n : ℕ} (hn : 2 ≤ n)
    {y : V} {ω : Ω} (hvy : v n ω ≠ y) :
    lastPassageTime v n y ω = lastPassageTime v (n - 1) y ω := by
  rw [lastPassageTime_def, ite_eq_right (by omega), lastPassageTime_def, ite_eq_right (by omega)]
  congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨h1, hjn⟩, hjy⟩ ↦ ⟨⟨h1, ?_⟩, hjy⟩, fun ⟨⟨h1, _⟩, hjy⟩ ↦ ⟨⟨h1, by omega⟩, hjy⟩⟩
  rcases eq_or_lt_of_le hjn with rfl | _ <;> [exact absurd hjy hvy; omega]
theorem lastPassageTime_le_iff [DecidableEq V] {v : ℕ → Ω → V} {i n : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) (y : V) (ω : Ω) :
    lastPassageTime v n y ω ≤ i ↔ ∀ j ∈ Finset.Ioc i n, v j ω ≠ y := by
  rw [lastPassageTime_def, ite_eq_right (by omega), max_le_iff]
  simp only [hi, true_and, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_Icc, id_eq, and_imp]
  refine ⟨fun h j hj hjy ↦ ?_, fun h j _ hjn hjy ↦ ?_⟩
  · obtain ⟨hij, hjn⟩ := Finset.mem_Ioc.mp hj; have := h j (by omega) hjn hjy; omega
  · by_contra! hij; exact h j (Finset.mem_Ioc.mpr ⟨hij, hjn⟩) hjy

/-- Fundamental duality between `lastPassageTime` and `returnTime`. -/
theorem lastPassageTime_le_iff_le_returnTime [DecidableEq V] {v : ℕ → Ω → V} {i n : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) (y : V) (ω : Ω) :
    lastPassageTime v n y ω ≤ i ↔ ((n - i + 1 : ℕ) : ℕ∞) ≤ returnTime v i y ω := by
  rw [lastPassageTime_le_iff hi hin, coe_le_returnTime_iff]
  exact ⟨fun h j hj ↦ h j (Finset.mem_Ioc.mpr ⟨by simp at hj; omega, by simp at hj; omega⟩),
    fun h j hj ↦ h j (Set.mem_Ico.mpr ⟨by simp at hj; omega, by simp at hj; omega⟩)⟩

/-- Stabilization of `lastPassageTime` inside a return excursion. -/
theorem lastPassageTime_eq_of_lt_returnTime [DecidableEq V] {v : ℕ → Ω → V} {i n : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) {y : V} {ω : Ω}
    (hret : ((n - i + 1 : ℕ) : ℕ∞) ≤ returnTime v i y ω) :
    lastPassageTime v n y ω = lastPassageTime v i y ω := by
  have hmiss := (lastPassageTime_le_iff hi hin y ω).mp
    ((lastPassageTime_le_iff_le_returnTime hi hin y ω).mpr hret)
  rw [lastPassageTime_def, ite_eq_right (by omega), lastPassageTime_def, ite_eq_right (by omega)]
  congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨h1, hjn⟩, hjy⟩ ↦ ⟨⟨h1, ?_⟩, hjy⟩, fun ⟨⟨h1, hji⟩, hjy⟩ ↦ ⟨⟨h1, hji.trans hin⟩, hjy⟩⟩
  by_contra! hij; exact hmiss j (Finset.mem_Ioc.mpr ⟨hij, hjn⟩) hjy
theorem Adapted.measurable_lastPassageTime {mΩ : MeasurableSpace Ω} [MeasurableSpace V]
    [DecidableEq V] {ℱ : Filtration ℕ mΩ} {v : ℕ → Ω → V} (hv : Adapted ℱ v)
    {y : V} (hy : MeasurableSet ({y} : Set V)) (n : ℕ) :
    Measurable[ℱ n] (lastPassageTime v n y) := by
  refine measurable_nat_of_le (ℱ n) _ fun t ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; rw [show {ω | lastPassageTime v 0 y ω ≤ t} = Set.univ from
      Set.eq_univ_of_forall fun ω ↦ by simp]; exact @MeasurableSet.univ Ω (ℱ 0)
  by_cases ht0 : t = 0
  · subst ht0; rw [show {ω | lastPassageTime v n y ω ≤ 0} = ∅ from
      Set.eq_empty_of_forall_notMem fun ω h ↦ by
        have := one_le_lastPassageTime (v := v) (Nat.pos_of_ne_zero hn0) y ω; dsimp at h; omega]
    exact @MeasurableSet.empty Ω (ℱ n)
  by_cases htn : t ≤ n
  · rw [show {ω | lastPassageTime v n y ω ≤ t} =
        ⋂ j ∈ Finset.Ioc t n, (v j) ⁻¹' ({y} : Set V)ᶜ from
      Set.ext fun ω ↦ by simp [lastPassageTime_le_iff (by omega) htn]]
    exact MeasurableSet.biInter (Finset.Ioc t n).countable_toSet fun j hj ↦
      ℱ.mono (Finset.mem_Ioc.mp hj).2 _ ((hv j) hy.compl)
  · rw [show {ω | lastPassageTime v n y ω ≤ t} = Set.univ from
      Set.eq_univ_of_forall fun ω ↦ (lastPassageTime_le v n y ω).trans (by omega)]
    exact @MeasurableSet.univ Ω (ℱ n)

section WindowExchange

/-- **Exact backward-to-forward window exchange identity.** -/
theorem sum_Icc_mul_sum_Icc_lastPassageTime_eq [DecidableEq V]
    (v : ℕ → Ω → V) (y : V) (ω : Ω) (N : ℕ) {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) :
    ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc (lastPassageTime v n y ω) n, f n i =
      ∑ i ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Ico i (N + 1)).filter
        (fun n ↦ ((n - i + 1 : ℕ) : ℕ∞) ≤ returnTime v i y ω), f n i := by
  have hL : ∀ n ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc (lastPassageTime v n y ω) n, f n i =
      ∑ i ∈ Finset.Icc 1 N,
        if lastPassageTime v n y ω ≤ i ∧ i ≤ n then f n i else 0 := fun n hn ↦ by
    have h1k := one_le_lastPassageTime (v := v) (Finset.mem_Icc.mp hn).1 y ω
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i; simp only [Finset.mem_Icc, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1k.trans h1, h2.trans (Finset.mem_Icc.mp hn).2⟩, h1, h2⟩,
      fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hR : ∀ i ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Ico i (N + 1)).filter
        (fun n ↦ ((n - i + 1 : ℕ) : ℕ∞) ≤ returnTime v i y ω), f n i =
      ∑ n ∈ Finset.Icc 1 N,
        if lastPassageTime v n y ω ≤ i ∧ i ≤ n then f n i else 0 := fun i hi ↦ by
    have hi1 := (Finset.mem_Icc.mp hi).1
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
    exact ⟨fun ⟨⟨hin, _⟩, hr⟩ ↦ ⟨⟨hi1.trans hin, by omega⟩,
        (lastPassageTime_le_iff_le_returnTime hi1 hin y ω).mpr hr, hin⟩,
      fun ⟨_, hl, hin⟩ ↦
        ⟨⟨hin, by omega⟩, (lastPassageTime_le_iff_le_returnTime hi1 hin y ω).mp hl⟩⟩
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]; exact (Finset.sum_congr rfl hR).symm

/-- **Dual window exchange lemma.** -/
theorem sum_Icc_mul_sum_Icc_lastPassageTime_le [DecidableEq V]
    {v : ℕ → Ω → V} {y : V} {ω : Ω} {N : ℕ} {c x : ℕ → ℝ}
    (hc_anti : AntitoneOn c (Set.Icc 1 N)) (hc_nonneg : ∀ n ∈ Set.Icc 1 N, 0 ≤ c n)
    (hx_nonneg : ∀ i ∈ Set.Icc 1 N, 0 ≤ x i)
    (hfin : ∀ i ∈ Finset.Icc 1 N, returnTime v i y ω ≠ ⊤) :
    ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc (lastPassageTime v n y ω) n, c n * x i ≤
      ∑ i ∈ Finset.Icc 1 N, c i * x i * (returnTime v i y ω).toENNReal.toReal := by
  rw [sum_Icc_mul_sum_Icc_lastPassageTime_eq]; refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_mem : i ∈ Set.Icc 1 N := Finset.mem_Icc.mp hi; set t : ℕ := (returnTime v i y ω).toNat
  have ht_eq : (t : ℕ∞) = returnTime v i y ω := ENat.natCast_toNat (hfin i hi)
  have hsub : (Finset.Ico i (N + 1)).filter
      (fun n ↦ ((n - i + 1 : ℕ) : ℕ∞) ≤ returnTime v i y ω) ⊆ Finset.Ico i (i + t) :=
    fun n hn ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
      rw [← ht_eq, ENat.natCast_le_natCast] at hn; exact ⟨hn.1.1, by omega⟩
  calc ∑ n ∈ (Finset.Ico i (N + 1)).filter
        (fun n ↦ ((n - i + 1 : ℕ) : ℕ∞) ≤ returnTime v i y ω), c n * x i
      ≤ ∑ _n ∈ (Finset.Ico i (N + 1)).filter
          (fun n ↦ ((n - i + 1 : ℕ) : ℕ∞) ≤ returnTime v i y ω), c i * x i :=
        Finset.sum_le_sum fun n hn ↦ by
          simp only [Finset.mem_filter, Finset.mem_Ico] at hn; exact mul_le_mul_of_nonneg_right
            (hc_anti hi_mem ⟨hi_mem.1.trans hn.1.1, by omega⟩ hn.1.1) (hx_nonneg i hi_mem)
    _ ≤ (Finset.Ico i (i + t)).card • (c i * x i) := by
        rw [Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
          (mul_nonneg (hc_nonneg i hi_mem) (hx_nonneg i hi_mem))
    _ = c i * x i * (returnTime v i y ω).toENNReal.toReal := by
        rw [nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left, ← ht_eq,
          ENat.toENNReal_coe, ENNReal.toReal_natCast, mul_comm]

/-- **Quadratic dual window exchange identity.** -/
theorem sum_Icc_mul_sum_Icc_lastPassageTime_quad_eq [DecidableEq V]
    (v : ℕ → Ω → V) (y : V) (ω : Ω) (N : ℕ) (x : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ((n - lastPassageTime v n y ω + 1 : ℕ) : ℝ) *
        (∑ i ∈ Finset.Icc (lastPassageTime v n y ω) n, x i) =
      ∑ i ∈ Finset.Icc 1 N, x i * (∑ n ∈ (Finset.Ico i (N + 1)).filter
          (fun n ↦ ((n - i + 1 : ℕ) : ℕ∞) ≤ returnTime v i y ω),
            ((n - lastPassageTime v i y ω + 1 : ℕ) : ℝ)) := by
  have hrewrite :
      ∑ n ∈ Finset.Icc 1 N, ((n - lastPassageTime v n y ω + 1 : ℕ) : ℝ) *
          (∑ i ∈ Finset.Icc (lastPassageTime v n y ω) n, x i) =
        ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc (lastPassageTime v n y ω) n,
          x i * ((n - lastPassageTime v n y ω + 1 : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hrewrite, sum_Icc_mul_sum_Icc_lastPassageTime_eq]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_; simp only [Finset.mem_filter, Finset.mem_Ico] at hn
  rw [lastPassageTime_eq_of_lt_returnTime (Finset.mem_Icc.mp hi).1 hn.1.1 hn.2]
theorem sum_Icc_mul_sum_Icc_lastPassageTime_quad_le [DecidableEq V]
    (v : ℕ → Ω → V) (y : V) (ω : Ω) (N : ℕ) (x : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ((n - lastPassageTime v n y ω + 1 : ℕ) : ℝ) *
        (∑ i ∈ Finset.Icc (lastPassageTime v n y ω) n, x i) ≤
      ∑ i ∈ Finset.Icc 1 N, x i * (∑ n ∈ (Finset.Ico i (N + 1)).filter
          (fun n ↦ ((n - i + 1 : ℕ) : ℕ∞) ≤ returnTime v i y ω),
            ((n - lastPassageTime v i y ω + 1 : ℕ) : ℝ)) :=
  (sum_Icc_mul_sum_Icc_lastPassageTime_quad_eq v y ω N x).le
theorem sum_Icc_one_nat_add_eq (d t : ℕ) : ∑ k ∈ Finset.Icc 1 t, ((d + k : ℕ) : ℝ) =
      (t : ℝ) * (d : ℝ) + (t : ℝ) * ((t : ℝ) + 1) / 2 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos t), ih]; push_cast; ring
theorem sum_Ico_filter_le_returnTime_le [DecidableEq V]
    {v : ℕ → Ω → V} {y : V} {ω : Ω} {N i : ℕ} (hfin : returnTime v i y ω ≠ ⊤) :
    ∑ n ∈ (Finset.Ico i (N + 1)).filter (fun n ↦ ((n - i + 1 : ℕ) : ℕ∞) ≤ returnTime v i y ω),
          ((n - lastPassageTime v i y ω + 1 : ℕ) : ℝ) ≤
      (returnTime v i y ω).toENNReal.toReal * ((i - lastPassageTime v i y ω : ℕ) : ℝ) +
        (returnTime v i y ω).toENNReal.toReal *
          ((returnTime v i y ω).toENNReal.toReal + 1) / 2 := by
  set t : ℕ := (returnTime v i y ω).toNat
  have ht_eq : (t : ℕ∞) = returnTime v i y ω := ENat.natCast_toNat hfin
  have hsub : (Finset.Ico i (N + 1)).filter
      (fun n ↦ ((n - i + 1 : ℕ) : ℕ∞) ≤ returnTime v i y ω) ⊆ Finset.Ico i (i + t) :=
    fun n hn ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
      rw [← ht_eq, ENat.natCast_le_natCast] at hn; exact ⟨hn.1.1, by omega⟩
  have hki : lastPassageTime v i y ω ≤ i := lastPassageTime_le v i y ω
  have hbij : ∑ n ∈ Finset.Ico i (i + t), ((n - lastPassageTime v i y ω + 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 t, ((i - lastPassageTime v i y ω + k : ℕ) : ℝ) :=
    Finset.sum_bij (fun n _ ↦ n - i + 1)
      (fun n hn ↦ Finset.mem_Icc.mpr ⟨by omega, by simp only [Finset.mem_Ico] at hn; omega⟩)
      (fun n₁ hn₁ n₂ hn₂ _ ↦ by simp only [Finset.mem_Ico] at hn₁ hn₂; omega)
      (fun k hk ↦ ⟨i + k - 1, Finset.mem_Ico.mpr ⟨by simp at hk; omega, by simp at hk; omega⟩,
        by simp at hk; omega⟩)
      (fun n hn ↦ by simp only [Finset.mem_Ico] at hn; congr 1; omega)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans <| by
    rw [← ht_eq, ENat.toENNReal_coe, ENNReal.toReal_natCast]
    exact (hbij.trans (sum_Icc_one_nat_add_eq (i - lastPassageTime v i y ω) t)).le
theorem sum_Icc_mul_sum_Icc_lastPassageTime_quad_le_returnTime [DecidableEq V]
    {v : ℕ → Ω → V} {y : V} {ω : Ω} {N : ℕ} {x : ℕ → ℝ} (hx_nonneg : ∀ i ∈ Set.Icc 1 N, 0 ≤ x i)
    (hfin : ∀ i ∈ Finset.Icc 1 N, returnTime v i y ω ≠ ⊤) :
    ∑ n ∈ Finset.Icc 1 N, ((n - lastPassageTime v n y ω + 1 : ℕ) : ℝ) *
        (∑ i ∈ Finset.Icc (lastPassageTime v n y ω) n, x i) ≤
      ∑ i ∈ Finset.Icc 1 N, x i *
        ((returnTime v i y ω).toENNReal.toReal * ((i - lastPassageTime v i y ω : ℕ) : ℝ) +
          (returnTime v i y ω).toENNReal.toReal *
            ((returnTime v i y ω).toENNReal.toReal + 1) / 2) :=
  (sum_Icc_mul_sum_Icc_lastPassageTime_quad_le v y ω N x).trans <| Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (sum_Ico_filter_le_returnTime_le (hfin i hi))
      (hx_nonneg i (Finset.mem_Icc.mp hi))

end WindowExchange
end LastPassageTime

/-! ### Maximum residual time `maxResidTime` and forward cover return time `coverReturnTime` -/

section MaxResidAndCoverReturn
variable {Ω V : Type*}

/-- Maximum residual time since the last visit to any state up to horizon `n : ℕ`. -/
def maxResidTime [Fintype V] [DecidableEq V] (v : ℕ → Ω → V) (n : ℕ) (ω : Ω) : ℕ :=
  Finset.univ.sup fun y ↦ n - lastPassageTime v n y ω
theorem maxResidTime_def [Fintype V] [DecidableEq V] (v : ℕ → Ω → V) (n : ℕ) (ω : Ω) :
    maxResidTime v n ω = Finset.univ.sup fun y ↦ n - lastPassageTime v n y ω := rfl
@[simp, grind =] theorem maxResidTime_zero [Fintype V] [DecidableEq V]
    (v : ℕ → Ω → V) (ω : Ω) : maxResidTime v 0 ω = 0 := by simp [maxResidTime_def]
theorem maxResidTime_le_sub_one [Fintype V] [DecidableEq V]
    {v : ℕ → Ω → V} {n : ℕ} (hn : 1 ≤ n) (ω : Ω) : maxResidTime v n ω ≤ n - 1 := by
  rw [maxResidTime_def, Finset.sup_le_iff]
  intro y _; have := one_le_lastPassageTime (v := v) hn y ω; omega
theorem maxResidTime_lt [Fintype V] [DecidableEq V]
    {v : ℕ → Ω → V} {n : ℕ} (hn : 1 ≤ n) (ω : Ω) : maxResidTime v n ω < n :=
  lt_of_le_of_lt (maxResidTime_le_sub_one hn ω) (Nat.sub_lt hn Nat.zero_lt_one)
theorem le_maxResidTime_iff [Fintype V] [Nonempty V] [DecidableEq V]
    (v : ℕ → Ω → V) (n i : ℕ) (ω : Ω) :
    i ≤ maxResidTime v n ω ↔ ∃ y : V, i ≤ n - lastPassageTime v n y ω := by
  rw [maxResidTime_def]; obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset V)
    Finset.univ_nonempty (fun y ↦ n - lastPassageTime v n y ω)
  exact ⟨fun h ↦ ⟨y₀, h.trans_eq hy₀⟩,
    fun ⟨y, hy⟩ ↦ hy.trans (Finset.le_sup (f := fun z ↦ n - lastPassageTime v n z ω)
      (Finset.mem_univ y))⟩
theorem exists_le_returnTime_of_le_maxResidTime [Fintype V] [Nonempty V] [DecidableEq V]
    {v : ℕ → Ω → V} {n i : ℕ} {ω : Ω} (hi : 1 ≤ i) (hmax : i ≤ maxResidTime v n ω) :
    1 ≤ n - i ∧ ∃ y : V, ((i + 1 : ℕ) : ℕ∞) ≤ returnTime v (n - i) y ω := by
  have hn : 1 ≤ n := by
    by_contra! h0; have hne : n = 0 := by omega
    subst hne; simp only [maxResidTime_zero] at hmax; omega
  have hle_sub : i ≤ n - 1 := hmax.trans (maxResidTime_le_sub_one hn ω)
  have h1ni : 1 ≤ n - i := by omega
  obtain ⟨y, hy⟩ := (le_maxResidTime_iff v n i ω).mp hmax; refine ⟨h1ni, y, ?_⟩
  have hret := (lastPassageTime_le_iff_le_returnTime h1ni (by omega : n - i ≤ n) y ω).mp
    (by omega : lastPassageTime v n y ω ≤ n - i)
  rwa [show n - (n - i) + 1 = i + 1 by omega] at hret
theorem Adapted.measurable_maxResidTime {mΩ : MeasurableSpace Ω} [Fintype V]
    [DecidableEq V] [MeasurableSpace V] {ℱ : Filtration ℕ mΩ} {v : ℕ → Ω → V}
    (hv : Adapted ℱ v) (hy : ∀ y : V, MeasurableSet ({y} : Set V)) (n : ℕ) :
    Measurable[ℱ n] (maxResidTime v n) := measurable_nat_of_le (ℱ n) _ fun t ↦ by
    rw [show {ω | maxResidTime v n ω ≤ t} = ⋂ y : V, {ω | n - lastPassageTime v n y ω ≤ t} from
      Set.ext fun ω ↦ by simp [maxResidTime_def, Finset.sup_le_iff]]
    exact MeasurableSet.iInter fun y ↦ (Set.to_countable (Set.Iic t)).measurableSet.preimage
      (measurable_const.sub (hv.measurable_lastPassageTime (hy y) n))

/-- Forward cover return time strictly after time `n : ℕ`. -/
noncomputable def coverReturnTime (v : ℕ → Ω → V) (n : ℕ) (ω : Ω) : ℕ∞ :=
  coverAfter v Set.univ (n + 1) ω - WithTop.some n
theorem coverReturnTime_def (v : ℕ → Ω → V) (n : ℕ) (ω : Ω) :
    coverReturnTime v n ω = coverAfter v Set.univ (n + 1) ω - WithTop.some n := rfl
theorem coverReturnTime_eq_iSup_returnTime [Finite V] [Nonempty V]
    (v : ℕ → Ω → V) (n : ℕ) (ω : Ω) : coverReturnTime v n ω = ⨆ y : V, returnTime v n y ω := by
  rw [coverReturnTime_def, coverAfter_eq_sSup_image_of_nonempty Set.univ_nonempty,
    Set.image_univ, sSup_range]
  obtain ⟨y₀, hy₀⟩ := Finite.exists_max fun y : V ↦ hittingAfter v {y} (n + 1) ω
  have hsup : (⨆ y : V, hittingAfter v {y} (n + 1) ω) = hittingAfter v {y₀} (n + 1) ω :=
    le_antisymm (iSup_le hy₀) (le_iSup (fun y : V ↦ hittingAfter v {y} (n + 1) ω) y₀)
  refine le_antisymm ?_ (iSup_le fun y ↦ ?_)
  · rw [hsup]; exact le_iSup (fun z ↦ returnTime v n z ω) y₀
  · rw [returnTime_def]
    exact tsub_le_tsub_right (le_iSup (fun z ↦ hittingAfter v {z} (n + 1) ω) y) _
theorem one_le_coverReturnTime (v : ℕ → Ω → V) (n : ℕ) (ω : Ω) :
    (1 : ℕ∞) ≤ coverReturnTime v n ω := by
  rw [coverReturnTime_def]; have hle := le_coverAfter v Set.univ (n + 1) ω
  cases hc : coverAfter v Set.univ (n + 1) ω with
  | top => change (1 : ℕ∞) ≤ (⊤ : ℕ∞) - (n : ℕ∞); simp
  | coe t =>
    rw [hc, WithTop.coe_le_coe] at hle
    change (1 : ℕ∞) ≤ (t : ℕ∞) - (n : ℕ∞); rw [← ENat.natCast_sub]; norm_cast; omega
theorem returnTime_le_coverReturnTime (v : ℕ → Ω → V) (n : ℕ) (y : V) (ω : Ω) :
    returnTime v n y ω ≤ coverReturnTime v n ω :=
  tsub_le_tsub_right (hittingAfter_singleton_le_coverAfter (Set.mem_univ y) (n + 1) ω) _
theorem measurable_coverReturnTime {mΩ : MeasurableSpace Ω} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {v : ℕ → Ω → V} (hv : ∀ k, Measurable (v k)) (n : ℕ) :
    Measurable (coverReturnTime v n) :=
  (measurable_of_countable (β := ℕ∞) (fun t : WithTop ℕ ↦ t - WithTop.some n)).comp
    (Adapted.isStoppingTime_coverAfter_of_finite (f := Filtration.const ℕ mΩ le_rfl)
      hv Set.finite_univ (n := n + 1)).measurable'

/-- **Pathwise residual-to-cover sum bound.** -/
theorem sum_Icc_maxResidTime_le_sum_Icc_coverReturnTime [Fintype V] [Nonempty V] [DecidableEq V]
    (v : ℕ → Ω → V) (N : ℕ) (ω : Ω) : ∑ n ∈ Finset.Icc 1 N, (maxResidTime v n ω : ℝ≥0∞) ≤
      ∑ m ∈ Finset.Icc 1 N, (coverReturnTime v m ω).toENNReal := by
  have hstep : ∀ n ∈ Finset.Icc 1 N, (maxResidTime v n ω : ℝ≥0∞) ≤ ∑ m ∈ Finset.Ico 1 n,
      if ((n - m + 1 : ℕ) : ℕ∞) ≤ coverReturnTime v m ω then (1 : ℝ≥0∞) else 0 := fun n hn ↦ by
    have hlt := maxResidTime_lt (v := v) (Finset.mem_Icc.mp hn).1 ω
    have hmax_eq : maxResidTime v n ω = ∑ i ∈ Finset.Ico 1 n,
        if i ≤ maxResidTime v n ω then 1 else 0 := by
      rw [← Finset.sum_filter, show (Finset.Ico 1 n).filter (fun i ↦ i ≤ maxResidTime v n ω) =
        Finset.Icc 1 (maxResidTime v n ω) from by ext; simp; omega, Finset.sum_const,
        smul_eq_mul, mul_one, Nat.card_Icc]; omega
    have hnat : maxResidTime v n ω ≤ ∑ i ∈ Finset.Ico 1 n,
        if ((i + 1 : ℕ) : ℕ∞) ≤ coverReturnTime v (n - i) ω then 1 else 0 := by
      rw [hmax_eq]; refine Finset.sum_le_sum fun i hi ↦ ?_; split_ifs with h1 h2
      · rfl
      · exfalso; obtain ⟨_, y, hy⟩ := exists_le_returnTime_of_le_maxResidTime
          (Finset.mem_Ico.mp hi).1 h1; exact h2 (hy.trans (returnTime_le_coverReturnTime v _ y ω))
      · exact Nat.zero_le _
      · rfl
    calc (maxResidTime v n ω : ℝ≥0∞) ≤ ((∑ i ∈ Finset.Ico 1 n,
          if ((i + 1 : ℕ) : ℕ∞) ≤ coverReturnTime v (n - i) ω then 1 else 0 : ℕ) : ℝ≥0∞) :=
          Nat.cast_le.mpr hnat
      _ = ∑ i ∈ Finset.Ico 1 n, if ((i + 1 : ℕ) : ℕ∞) ≤
            coverReturnTime v (n - i) ω then (1 : ℝ≥0∞) else 0 := by
          push_cast; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      _ = ∑ m ∈ Finset.Ico 1 n, if ((n - m + 1 : ℕ) : ℕ∞) ≤
            coverReturnTime v m ω then (1 : ℝ≥0∞) else 0 := Finset.sum_bij (fun i _ ↦ n - i)
          (fun i hi ↦ Finset.mem_Ico.mpr ⟨by simp at hi; omega, by simp at hi; omega⟩)
          (fun i₁ hi₁ i₂ hi₂ _ ↦ by simp at hi₁ hi₂; omega)
          (fun m hm ↦ ⟨n - m, Finset.mem_Ico.mpr ⟨by simp at hm; omega, by simp at hm; omega⟩,
            by simp at hm; omega⟩) (fun i hi ↦ by simp at hi; rw [show n - (n - i) = i by omega])
  calc ∑ n ∈ Finset.Icc 1 N, (maxResidTime v n ω : ℝ≥0∞)
      ≤ ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ico 1 n,
          if ((n - m + 1 : ℕ) : ℕ∞) ≤ coverReturnTime v m ω then (1 : ℝ≥0∞) else 0 :=
        Finset.sum_le_sum hstep
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m < n ∧ ((n - m + 1 : ℕ) : ℕ∞) ≤ coverReturnTime v m ω then (1 : ℝ≥0∞) else 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnN := (Finset.mem_Icc.mp hn).2
        have h1 : ∀ m ∈ Finset.Ico 1 n, (if ((n - m + 1 : ℕ) : ℕ∞) ≤
            coverReturnTime v m ω then (1 : ℝ≥0∞) else 0) =
            if m < n ∧ ((n - m + 1 : ℕ) : ℕ∞) ≤ coverReturnTime v m ω then 1 else 0 :=
          fun m hm ↦ by simp only [(Finset.mem_Ico.mp hm).2, true_and]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext m
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
        exact ⟨fun h ↦ ⟨⟨h.1.1, h.1.2.le.trans hnN⟩, h.2⟩, fun h ↦ ⟨⟨h.1.1, h.2.1⟩, h.2⟩⟩
    _ ≤ ∑ m ∈ Finset.Icc 1 N, (coverReturnTime v m ω).toENNReal := by
        refine Finset.sum_le_sum fun m _ ↦ ?_; cases hc : coverReturnTime v m ω with
        | top => rw [ENat.toENNReal_top]; exact le_top
        | coe t =>
          rw [ENat.toENNReal_coe, ← Finset.sum_filter]
          have hsub : (Finset.Icc 1 N).filter (fun n ↦ m < n ∧ ((n - m + 1 : ℕ) : ℕ∞) ≤
              (t : ℕ∞)) ⊆ Finset.Ioc m (m + t) := fun n hn ↦ by
            simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
            rw [ENat.natCast_le_natCast] at hn; exact ⟨hn.2.1, by omega⟩
          simpa using (Nat.cast_le (α := ℝ≥0∞).mpr ((Finset.card_le_card hsub).trans (by simp)))

end MaxResidAndCoverReturn
end MeasureTheory

/-! ### Recurrent sampling, conditional return suprema, and cover-time bounds -/

namespace ProbabilityTheory
section RecurrentDefinitions

private lemma apply_le_sInf_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] (m : MeasurableSpace Ω) (g : Set Ω → ℝ≥0∞)
    (hg0 : ∀ B, P B = 0 → g B = 0) {A : Set Ω} (hA : MeasurableSet[m] A) :
    g A ≤ sInf {C : ℝ≥0∞ | ∀ B, MeasurableSet[m] B → g B ≤ C * P B} * P A := by
  by_cases hPA0 : P A = 0
  · rw [hg0 A hPA0, hPA0, mul_zero]
  · exact (ENNReal.div_le_iff_le_mul (Or.inl hPA0) (Or.inl (measure_ne_top P A))).mp
      (le_sInf fun C hC ↦ ENNReal.div_le_of_le_mul (hC A hA))
private lemma one_le_lintegral_enat_toENNReal {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (τ : Ω → ℕ∞) (h1 : ∀ ω, (1 : ℕ∞) ≤ τ ω) :
    (1 : ℝ≥0∞) ≤ ∫⁻ ω in Set.univ, (τ ω).toENNReal ∂P := by
  rw [Measure.restrict_univ]; exact (by simp : (1 : ℝ≥0∞) = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P).trans_le
    (lintegral_mono fun ω ↦ by simpa using ENat.toENNReal_mono (h1 ω))
private lemma ae_condExp_le_of_setLIntegral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f : Ω → ℝ} (hf_meas : @Measurable Ω ℝ mΩ _ f) (hf_nn : ∀ ω, 0 ≤ f ω) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ A : Set Ω, MeasurableSet[m] A →
      ∫⁻ ω in A, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal C * P A) :
    Integrable f P ∧ (∀ᵐ ω ∂P, P[f | m] ω ≤ C) ∧
      eLpNormEssSup (P[f | m]) P ≤ ENNReal.ofReal C ∧ ∫ ω, f ω ∂P ≤ C * P.real Set.univ := by
  have huniv : ∫⁻ ω, ‖f ω‖ₑ ∂P < ⊤ := by
    have h := hbound Set.univ MeasurableSet.univ; rw [Measure.restrict_univ] at h
    simp_rw [fun ω ↦ show ‖f ω‖ₑ = ENNReal.ofReal (f ω) by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn ω)]]
    exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P Set.univ))
  have hint : Integrable f P := ⟨hf_meas.aestronglyMeasurable, huniv⟩
  have hae_cond : ∀ᵐ ω ∂P, P[f | m] ω ≤ C := by
    by_contra hnot; rw [ae_iff] at hnot; simp only [not_le] at hnot
    have hS : MeasurableSet[m] {ω | C < P[f | m] ω} :=
      stronglyMeasurable_condExp.measurable (measurableSet_Ioi : MeasurableSet (Set.Ioi C))
    have hgt := setIntegral_gt_gt hC integrable_condExp.integrableOn hnot
    rw [setIntegral_condExp hm hint hS] at hgt
    have hofReal : ENNReal.ofReal (∫ ω in {ω | C < P[f | m] ω}, f ω ∂P) ≤
        ENNReal.ofReal (C * P.real {ω | C < P[f | m] ω}) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ hf_nn),
        ENNReal.ofReal_mul hC, ofReal_measureReal]; exact hbound _ hS
    linarith [(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC measureReal_nonneg)).mp hofReal]
  have hae_nn : 0 ≤ᵐ[P] P[f | m] := condExp_nonneg (ae_of_all _ hf_nn)
  refine ⟨hint, hae_cond, eLpNormEssSup_le_of_ae_eNorm_bound ?_, ?_⟩
  · filter_upwards [hae_nn, hae_cond] with ω h0 hle
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg h0]; exact ENNReal.ofReal_le_ofReal hle
  · have hbu := hbound Set.univ MeasurableSet.univ; rw [Measure.restrict_univ] at hbu
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC measureReal_nonneg)).mp ?_
    rwa [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn),
      ENNReal.ofReal_mul hC, ofReal_measureReal]

/-- A process `v : ℕ → Ω → V` satisfies **recurrent sampling** with respect to `P` and `ℱ` when
`v` is `ℱ`-adapted and each state `y : V` admits a uniform finite bound `C` on its
`ℱ n`-conditional expected forward return time for all `n ≥ 1`. -/
structure IsRecurrentSampling {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
    (v : ℕ → Ω → V) : Prop where
  adapted : Adapted ℱ v
  cond_return_le : ∀ y : V, ∃ C : ℝ≥0, ∀ n : ℕ, 1 ≤ n → ∀ A : Set Ω, MeasurableSet[ℱ n] A →
      ∫⁻ ω in A, (returnTime v n y ω).toENNReal ∂P ≤ (C : ℝ≥0∞) * P A
theorem isRecurrentSampling_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
    (v : ℕ → Ω → V) : IsRecurrentSampling P ℱ v ↔ Adapted ℱ v ∧ ∀ y : V, ∃ C : ℝ≥0,
      ∀ n : ℕ, 1 ≤ n → ∀ A : Set Ω, MeasurableSet[ℱ n] A →
        ∫⁻ ω in A, (returnTime v n y ω).toENNReal ∂P ≤ (C : ℝ≥0∞) * P A :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩
theorem setLIntegral_returnTime_le_iff_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*}
    [MeasurableSpace V] [MeasurableSingletonClass V] {v : ℕ → Ω → V} (hv : Adapted ℱ v)
    (n : ℕ) (y : V) (C : ℝ≥0) : (∀ A : Set Ω, MeasurableSet[ℱ n] A →
        ∫⁻ ω in A, (returnTime v n y ω).toENNReal ∂P ≤ (C : ℝ≥0∞) * P A) ↔
      (∀ᵐ ω ∂P, returnTime v n y ω ≠ ⊤) ∧
        Integrable (fun ω ↦ (returnTime v n y ω).toENNReal.toReal) P ∧
          ∀ᵐ ω ∂P, P[(fun ω' ↦ (returnTime v n y ω').toENNReal.toReal) | ℱ n] ω ≤ (C : ℝ) := by
  have hm_enn : Measurable fun ω ↦ (returnTime v n y ω).toENNReal :=
    (measurable_of_countable _).comp (hv.measurable_returnTime (measurableSet_singleton y) n)
  let f : Ω → ℝ := fun ω ↦ (returnTime v n y ω).toENNReal.toReal; constructor
  · intro hbound
    have huniv : ∫⁻ ω, (returnTime v n y ω).toENNReal ∂P < ⊤ := by
      have h' := hbound Set.univ MeasurableSet.univ; rw [Measure.restrict_univ] at h'
      exact h'.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top P Set.univ))
    have hcond := ae_condExp_le_of_setLIntegral_le P (ℱ.le n)
      ((measurable_of_countable (fun t : ℕ∞ ↦ t.toENNReal.toReal)).comp
        (hv.measurable_returnTime (measurableSet_singleton y) n))
      (fun _ ↦ ENNReal.toReal_nonneg) C.coe_nonneg fun A hA ↦ by
        rw [ENNReal.ofReal_coe_nnreal]
        exact (lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le).trans (hbound A hA)
    exact ⟨(ae_lt_top hm_enn huniv.ne).mono fun ω h htop ↦
      h.ne (by rw [htop, ENat.toENNReal_top]), hcond.1, hcond.2.1⟩
  · rintro ⟨hae_fin, hint, hae_cond⟩ A hA
    have hae_eq : ∀ᵐ ω ∂(P.restrict A), (returnTime v n y ω).toENNReal = ENNReal.ofReal (f ω) := by
      filter_upwards [ae_restrict_of_ae hae_fin] with ω hω
      exact (ENNReal.ofReal_toReal (ENat.toENNReal_ne_top.mpr hω)).symm
    rw [lintegral_congr_ae hae_eq, ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg), ← setIntegral_condExp (ℱ.le n) hint hA]
    have hmono := setIntegral_mono_ae integrable_condExp.integrableOn
      (integrableOn_const (measure_ne_top P A)) hae_cond
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact (ENNReal.ofReal_le_ofReal hmono).trans_eq <| by
      rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_measureReal]
theorem isRecurrentSampling_iff_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ)
    {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] (v : ℕ → Ω → V) :
    IsRecurrentSampling P ℱ v ↔ Adapted ℱ v ∧ ∀ y : V, ∃ C : ℝ≥0, ∀ n : ℕ, 1 ≤ n →
        (∀ᵐ ω ∂P, returnTime v n y ω ≠ ⊤) ∧
          Integrable (fun ω ↦ (returnTime v n y ω).toENNReal.toReal) P ∧
            ∀ᵐ ω ∂P, P[(fun ω' ↦ (returnTime v n y ω').toENNReal.toReal) | ℱ n] ω ≤ (C : ℝ) := by
  rw [isRecurrentSampling_iff]
  exact and_congr_right fun hv ↦ forall_congr' fun y ↦ exists_congr fun C ↦
    forall₂_congr fun n _ ↦ setLIntegral_returnTime_le_iff_condExp P ℱ hv n y C

/-- Conditional expected return-time essential supremum at time `n` for state `y`. -/
noncomputable def condReturnEssSup {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {V : Type*} (v : ℕ → Ω → V) (n : ℕ) (y : V) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ∀ A : Set Ω, MeasurableSet[ℱ n] A →
    ∫⁻ ω in A, (returnTime v n y ω).toENNReal ∂P ≤ C * P A}
theorem condReturnEssSup_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {V : Type*} (v : ℕ → Ω → V) (n : ℕ) (y : V) :
    condReturnEssSup P ℱ v n y = sInf {C : ℝ≥0∞ | ∀ A : Set Ω, MeasurableSet[ℱ n] A →
        ∫⁻ ω in A, (returnTime v n y ω).toENNReal ∂P ≤ C * P A} := rfl
theorem setLIntegral_returnTime_le_condReturnEssSup_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*}
    (v : ℕ → Ω → V) (n : ℕ) (y : V) {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    ∫⁻ ω in A, (returnTime v n y ω).toENNReal ∂P ≤ condReturnEssSup P ℱ v n y * P A :=
  apply_le_sInf_mul P (ℱ n) (fun B ↦ ∫⁻ ω in B, (returnTime v n y ω).toENNReal ∂P)
    (fun B hB ↦ by rw [Measure.restrict_eq_zero.mpr hB, lintegral_zero_measure]) hA
theorem condReturnEssSup_le_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*} (v : ℕ → Ω → V)
    (n : ℕ) (y : V) (C : ℝ≥0∞) :
    condReturnEssSup P ℱ v n y ≤ C ↔ ∀ A : Set Ω, MeasurableSet[ℱ n] A →
        ∫⁻ ω in A, (returnTime v n y ω).toENNReal ∂P ≤ C * P A :=
  ⟨fun h A hA ↦ (setLIntegral_returnTime_le_condReturnEssSup_mul P ℱ v n y hA).trans
    (by gcongr), fun h ↦ sInf_le h⟩
theorem one_le_condReturnEssSup {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*} (v : ℕ → Ω → V)
    (n : ℕ) (y : V) : 1 ≤ condReturnEssSup P ℱ v n y := by
  simpa using (one_le_lintegral_enat_toENNReal P _ (one_le_returnTime v n y)).trans
    (setLIntegral_returnTime_le_condReturnEssSup_mul P ℱ v n y MeasurableSet.univ)
theorem condReturnEssSup_eq_eLpNormEssSup_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ)
    {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
    {v : ℕ → Ω → V} (hv : Adapted ℱ v) (n : ℕ) (y : V) (hfin : condReturnEssSup P ℱ v n y < ⊤) :
    condReturnEssSup P ℱ v n y =
      eLpNormEssSup (P[(fun ω ↦ (returnTime v n y ω).toENNReal.toReal) | ℱ n]) P := by
  let f : Ω → ℝ := fun ω ↦ (returnTime v n y ω).toENNReal.toReal
  have hae_nn : 0 ≤ᵐ[P] P[f | ℱ n] := condExp_nonneg (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
  refine le_antisymm ?_ ?_
  · by_cases htop : eLpNormEssSup (P[f | ℱ n]) P = ⊤
    · rw [htop]; exact le_top
    · lift eLpNormEssSup (P[f | ℱ n]) P to ℝ≥0 using htop with C₀ hC₀
      have hae_le : ∀ᵐ ω ∂P, P[f | ℱ n] ω ≤ (C₀ : ℝ) := by
        filter_upwards [hae_nn, ae_le_eLpNormEssSup (f := P[f | ℱ n]) (μ := P)] with ω h0 hn
        rw [← hC₀, Real.eNorm_eq_ofReal_abs, abs_of_nonneg h0, ← ENNReal.ofReal_coe_nnreal] at hn
        exact (ENNReal.ofReal_le_ofReal_iff C₀.coe_nonneg).mp hn
      have huniv : ∫⁻ ω, (returnTime v n y ω).toENNReal ∂P < ⊤ := by
        have h := setLIntegral_returnTime_le_condReturnEssSup_mul P ℱ v n y MeasurableSet.univ
        rw [Measure.restrict_univ] at h
        exact h.trans_lt (ENNReal.mul_lt_top hfin (measure_lt_top P Set.univ))
      have hm : Measurable fun ω ↦ (returnTime v n y ω).toENNReal :=
        (measurable_of_countable _).comp (hv.measurable_returnTime (measurableSet_singleton y) n)
      rw [condReturnEssSup_le_iff, ← hC₀]
      exact (setLIntegral_returnTime_le_iff_condExp P ℱ hv n y C₀).mpr
        ⟨(ae_lt_top hm huniv.ne).mono fun ω h ht ↦ h.ne (by rw [ht, ENat.toENNReal_top]),
          integrable_toReal_of_lintegral_ne_top hm.aemeasurable huniv.ne, hae_le⟩
  · lift condReturnEssSup P ℱ v n y to ℝ≥0 using hfin.ne with C₀ hC₀
    have hae_le := ((setLIntegral_returnTime_le_iff_condExp P ℱ hv n y C₀).mp
      ((condReturnEssSup_le_iff P ℱ v n y C₀).mp hC₀.symm.le)).2.2
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hae_nn, hae_le] with ω h0 hle
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg h0, ENNReal.ofReal_le_coe]; exact hle

/-- Uniform worst-case conditional return time `tHit P ℱ v` over all `n ≥ 1` and `y : V`. -/
noncomputable def tHit {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {V : Type*} (v : ℕ → Ω → V) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n) (y : V), condReturnEssSup P ℱ v n y
theorem tHit_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {V : Type*} (v : ℕ → Ω → V) :
    tHit P ℱ v = ⨆ (n : ℕ) (_ : 1 ≤ n) (y : V), condReturnEssSup P ℱ v n y := rfl
theorem condReturnEssSup_le_tHit {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {V : Type*} (v : ℕ → Ω → V) {n : ℕ} (hn : 1 ≤ n) (y : V) :
    condReturnEssSup P ℱ v n y ≤ tHit P ℱ v :=
  le_iSup_of_le n <| le_iSup_of_le hn <| le_iSup (fun z ↦ condReturnEssSup P ℱ v n z) y
theorem setLIntegral_returnTime_le_tHit_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*} (v : ℕ → Ω → V)
    {n : ℕ} (hn : 1 ≤ n) (y : V) {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    ∫⁻ ω in A, (returnTime v n y ω).toENNReal ∂P ≤ tHit P ℱ v * P A :=
  (setLIntegral_returnTime_le_condReturnEssSup_mul P ℱ v n y hA).trans
    (by have := condReturnEssSup_le_tHit P ℱ v hn y; gcongr)
theorem one_le_tHit {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*} [Nonempty V] (v : ℕ → Ω → V) :
    1 ≤ tHit P ℱ v := let ⟨y⟩ := ‹Nonempty V›
  (one_le_condReturnEssSup P ℱ v 1 y).trans (condReturnEssSup_le_tHit P ℱ v le_rfl y)
theorem IsRecurrentSampling.tHit_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {v : ℕ → Ω → V} (h : IsRecurrentSampling P ℱ v) :
    tHit P ℱ v < ⊤ := by
  choose C hC using h.cond_return_le
  have hle : tHit P ℱ v ≤ ⨆ y : V, (C y : ℝ≥0∞) := iSup_le fun n ↦ iSup_le fun hn ↦
    iSup_le fun y ↦ (sInf_le (hC y n hn)).trans (le_iSup (fun z ↦ (C z : ℝ≥0∞)) y)
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [iSup_of_empty] at hle; exact hle.trans_lt (by simp)
  · obtain ⟨_, hy₀⟩ := Finite.exists_max fun y : V ↦ (C y : ℝ≥0∞)
    exact (hle.trans (iSup_le hy₀)).trans_lt ENNReal.coe_lt_top
theorem IsRecurrentSampling.ae_returnTime_ne_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {V : Type*}
    [MeasurableSpace V] [MeasurableSingletonClass V] {v : ℕ → Ω → V}
    (h : IsRecurrentSampling P ℱ v) {n : ℕ} (hn : 1 ≤ n) (y : V) :
    ∀ᵐ ω ∂P, returnTime v n y ω ≠ ⊤ := let ⟨C, hC⟩ := h.cond_return_le y
  ((setLIntegral_returnTime_le_iff_condExp P ℱ h.adapted n y C).mp (hC n hn)).1
theorem IsRecurrentSampling.integrable_returnTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {V : Type*}
    [MeasurableSpace V] [MeasurableSingletonClass V] {v : ℕ → Ω → V}
    (h : IsRecurrentSampling P ℱ v) {n : ℕ} (hn : 1 ≤ n) (y : V) :
    Integrable (fun ω ↦ (returnTime v n y ω).toENNReal.toReal) P :=
  let ⟨C, hC⟩ := h.cond_return_le y
  ((setLIntegral_returnTime_le_iff_condExp P ℱ h.adapted n y C).mp (hC n hn)).2.1

/-- Conditional expected `π`-weighted return-time essential supremum at time `n`. -/
noncomputable def condTargetReturnEssSup {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {V : Type*} [Fintype V] (v : ℕ → Ω → V) (π : V → ℝ) (n : ℕ) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ∀ A : Set Ω, MeasurableSet[ℱ n] A →
    ∑ y : V, ENNReal.ofReal (π y) * ∫⁻ ω in A, (returnTime v n y ω).toENNReal ∂P ≤ C * P A}
theorem condTargetReturnEssSup_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {V : Type*} [Fintype V] (v : ℕ → Ω → V) (π : V → ℝ) (n : ℕ) :
    condTargetReturnEssSup P ℱ v π n = sInf {C : ℝ≥0∞ | ∀ A : Set Ω, MeasurableSet[ℱ n] A →
      ∑ y : V, ENNReal.ofReal (π y) * ∫⁻ ω in A, (returnTime v n y ω).toENNReal ∂P ≤ C * P A} :=
  rfl

/-- Uniform worst-case conditional `π`-weighted return time `tTarget P ℱ v π`. -/
noncomputable def tTarget {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {V : Type*} [Fintype V] (v : ℕ → Ω → V) (π : V → ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n), condTargetReturnEssSup P ℱ v π n
theorem tTarget_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {V : Type*} [Fintype V] (v : ℕ → Ω → V) (π : V → ℝ) :
    tTarget P ℱ v π = ⨆ (n : ℕ) (_ : 1 ≤ n), condTargetReturnEssSup P ℱ v π n := rfl
theorem setLIntegral_condTargetReturn_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*} [Fintype V] (v : ℕ → Ω → V)
    (π : V → ℝ) (n : ℕ) {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    ∑ y : V, ENNReal.ofReal (π y) * ∫⁻ ω in A, (returnTime v n y ω).toENNReal ∂P ≤
      condTargetReturnEssSup P ℱ v π n * P A :=
  apply_le_sInf_mul P (ℱ n)
    (fun B ↦ ∑ y : V, ENNReal.ofReal (π y) * ∫⁻ ω in B, (returnTime v n y ω).toENNReal ∂P)
    (fun B hB ↦ by simp [Measure.restrict_eq_zero.mpr hB]) hA
theorem tTarget_le_tHit {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*} [Fintype V] (v : ℕ → Ω → V)
    {π : V → ℝ} (hπ_nonneg : ∀ y : V, 0 ≤ π y) (hπ_sum : ∑ y : V, π y = 1) :
    tTarget P ℱ v π ≤ tHit P ℱ v := by
  have hsum : ∑ y : V, ENNReal.ofReal (π y) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hπ_nonneg y), hπ_sum, ENNReal.ofReal_one]
  refine iSup_le fun n ↦ iSup_le fun hn ↦ sInf_le fun A hA ↦ ?_
  calc ∑ y : V, ENNReal.ofReal (π y) * ∫⁻ ω in A, (returnTime v n y ω).toENNReal ∂P
      ≤ ∑ y : V, ENNReal.ofReal (π y) * (tHit P ℱ v * P A) := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_right (setLIntegral_returnTime_le_tHit_mul P ℱ v hn y hA) _
    _ = tHit P ℱ v * P A := by rw [← Finset.sum_mul, hsum, one_mul]
theorem one_le_tTarget {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*} [Fintype V] (v : ℕ → Ω → V)
    {π : V → ℝ} (hπ_nonneg : ∀ y : V, 0 ≤ π y) (hπ_sum : ∑ y : V, π y = 1) :
    1 ≤ tTarget P ℱ v π := by
  have hsum : ∑ y : V, ENNReal.ofReal (π y) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hπ_nonneg y), hπ_sum, ENNReal.ofReal_one]
  have h1 : (1 : ℝ≥0∞) ≤ condTargetReturnEssSup P ℱ v π 1 := by
    simpa [hsum] using (calc (1 : ℝ≥0∞) = ∑ y : V, ENNReal.ofReal (π y) * 1 := by simp [hsum]
      _ ≤ ∑ y : V, ENNReal.ofReal (π y) * ∫⁻ ω in Set.univ, (returnTime v 1 y ω).toENNReal ∂P :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_right
          (one_le_lintegral_enat_toENNReal P _ (one_le_returnTime v 1 y)) _
      _ ≤ _ := setLIntegral_condTargetReturn_le P ℱ v π 1 MeasurableSet.univ)
  exact h1.trans (le_iSup_of_le 1 (le_iSup (fun _ ↦ condTargetReturnEssSup P ℱ v π 1) le_rfl))

/-- Conditional expected forward cover return-time essential supremum at time `n`. -/
noncomputable def condCoverEssSup {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {V : Type*} (v : ℕ → Ω → V) (n : ℕ) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ∀ A : Set Ω, MeasurableSet[ℱ n] A →
    ∫⁻ ω in A, (coverReturnTime v n ω).toENNReal ∂P ≤ C * P A}
theorem condCoverEssSup_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {V : Type*} (v : ℕ → Ω → V) (n : ℕ) :
    condCoverEssSup P ℱ v n = sInf {C : ℝ≥0∞ | ∀ A : Set Ω, MeasurableSet[ℱ n] A →
      ∫⁻ ω in A, (coverReturnTime v n ω).toENNReal ∂P ≤ C * P A} := rfl

/-- Uniform worst-case conditional forward cover time `tCov P ℱ v`. -/
noncomputable def tCov {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {V : Type*} (v : ℕ → Ω → V) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n), condCoverEssSup P ℱ v n
theorem tCov_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {V : Type*} (v : ℕ → Ω → V) :
    tCov P ℱ v = ⨆ (n : ℕ) (_ : 1 ≤ n), condCoverEssSup P ℱ v n := rfl
theorem setLIntegral_coverReturnTime_le_tCov_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*} (v : ℕ → Ω → V)
    {n : ℕ} (hn : 1 ≤ n) {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    ∫⁻ ω in A, (coverReturnTime v n ω).toENNReal ∂P ≤ tCov P ℱ v * P A :=
  (apply_le_sInf_mul P (ℱ n) (fun B ↦ ∫⁻ ω in B, (coverReturnTime v n ω).toENNReal ∂P)
    (fun B hB ↦ by rw [Measure.restrict_eq_zero.mpr hB, lintegral_zero_measure]) hA).trans <| by
    have : condCoverEssSup P ℱ v n ≤ tCov P ℱ v :=
      le_iSup_of_le n (le_iSup (fun _ ↦ condCoverEssSup P ℱ v n) hn)
    change condCoverEssSup P ℱ v n * P A ≤ _; gcongr
theorem one_le_tCov {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*} (v : ℕ → Ω → V) :
    1 ≤ tCov P ℱ v := by
  simpa using (one_le_lintegral_enat_toENNReal P _ (one_le_coverReturnTime v 1)).trans
    (setLIntegral_coverReturnTime_le_tCov_mul P ℱ v le_rfl MeasurableSet.univ)
theorem tHit_le_tCov {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*} (v : ℕ → Ω → V) :
    tHit P ℱ v ≤ tCov P ℱ v :=
  iSup_le fun n ↦ iSup_le fun hn ↦ iSup_le fun y ↦ (condReturnEssSup_le_iff ..).mpr fun _ hA ↦
    (lintegral_mono fun ω ↦ ENat.toENNReal_mono (returnTime_le_coverReturnTime v n y ω)).trans
      (setLIntegral_coverReturnTime_le_tCov_mul P ℱ v hn hA)

end RecurrentDefinitions

/-! ### Iterated block decay, exponential and polynomial moments, and cover-time bound -/

section MomentsAndCoverBound

private lemma rpow_neg_le_one_sub_half {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    (2 : ℝ) ^ (-x) ≤ 1 - x / 2 := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  have hneg : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
  rw [Real.rpow_def_of_pos zero_lt_two, show Real.log 2 * -x =
    (1 - x) • (0 : ℝ) + x • (-Real.log 2) by simp only [smul_eq_mul]; ring]
  exact hconv.trans_eq (by simp only [smul_eq_mul, Real.exp_zero, hneg]; ring)
private lemma tsum_half_pow : ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k = 2 := by
  have h2 : ((2 : ℝ≥0)⁻¹ : ℝ≥0) < 1 := by norm_num
  have hsub : (1 - (2 : ℝ≥0)⁻¹)⁻¹ = (2 : ℝ≥0) := by apply NNReal.coe_injective; norm_num
  refine (tsum_congr fun k ↦ (by rw [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num),
    ENNReal.coe_ofNat] : ((2 : ℝ≥0∞)⁻¹) ^ k = ((((2 : ℝ≥0)⁻¹ : NNReal) ^ k : ℝ≥0) : ℝ≥0∞))).trans
    ?_
  rw [← ENNReal.coe_tsum (NNReal.summable_geometric h2), (NNReal.hasSum_geometric h2).tsum_eq,
    hsub]; norm_num
private lemma tsum_ennreal_ofReal_pow_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, ENNReal.ofReal (r ^ k) = ENNReal.ofReal (1 - r)⁻¹ := by
  let r₀ : ℝ≥0 := ⟨r, hr0⟩; have hr₀ : r₀ < 1 := hr1
  have hsub : (1 - r₀ : ℝ≥0) = ⟨1 - r, sub_nonneg.mpr hr1.le⟩ := by
    ext; rw [NNReal.coe_sub hr₀.le]; rfl
  refine (tsum_congr fun k ↦ (by rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]; rfl :
    ENNReal.ofReal (r ^ k) = (((r₀ ^ k : ℝ≥0)) : ℝ≥0∞))).trans ?_
  rw [← ENNReal.coe_tsum (NNReal.summable_geometric hr₀), (NNReal.hasSum_geometric hr₀).tsum_eq,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, hsub]; rfl
private lemma tsum_ennreal_eq_sum_add_tsum (f : ℕ → ℝ≥0∞) (N : ℕ) :
    ∑' i : ℕ, f i = (∑ i ∈ Finset.range N, f i) + ∑' j : ℕ, f (N + j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]; congr 1
    have hs := tsum_eq_zero_add' (f := fun j ↦ f (N + j)) CompleteLattice.summable
    simp only [add_zero] at hs; rw [hs]; congr 1; exact tsum_congr fun j ↦ congrArg f (by ring)
private lemma exists_nat_block_ge_two_mul {t : ℝ≥0∞} (ht : t < ⊤) :
    ∃ m : ℕ, 0 < m ∧ 2 * t ≤ (m : ℝ≥0∞) ∧ (m : ℝ≥0∞) ≤ 2 * t + 1 := by
  let m : ℕ := Nat.floor (2 * t.toReal) + 1
  have h2t : 2 * t = ENNReal.ofReal (2 * t.toReal) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal ht.ne]
  refine ⟨m, Nat.succ_pos _, ?_, ?_⟩
  · rw [h2t, ← ENNReal.ofReal_natCast m]; exact ENNReal.ofReal_le_ofReal (by
      simpa [m, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (2 * t.toReal)).le)
  · rw [h2t, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
      ← ENNReal.ofReal_natCast m]
    exact ENNReal.ofReal_le_ofReal (by push_cast [m]; linarith [Nat.floor_le (by positivity :
      0 ≤ 2 * t.toReal)])
private lemma ofReal_exp_mul_le_tsum {Ω : Type*} (τ : Ω → ℕ∞)
    {m : ℕ} (hm_pos : 0 < m) {s : ℝ} (hs_pos : 0 < s) (ω : Ω) :
    ENNReal.ofReal (Real.exp (s * (τ ω).toENNReal.toReal)) ≤
      ∑' k : ℕ, ({ω' | ((k * m : ℕ) : ℕ∞) ≤ τ ω'}).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (s * (((k + 1) * m : ℕ) : ℝ)))) ω := by
  let g : ℕ → Ω → ℝ≥0∞ := fun k ↦ ({ω' | ((k * m : ℕ) : ℕ∞) ≤ τ ω'}).indicator
    (fun _ ↦ ENNReal.ofReal (Real.exp (s * (((k + 1) * m : ℕ) : ℝ))))
  change ENNReal.ofReal (Real.exp (s * (τ ω).toENNReal.toReal)) ≤ ∑' k : ℕ, g k ω
  cases h : τ ω with
  | top =>
    have h0 : ENNReal.ofReal (Real.exp (s * (0 : ℝ))) ≤ g 0 ω := by
      dsimp [g]; rw [Set.indicator_apply]; split_ifs with hm
      · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by positivity) hs_pos.le))
      · exact (hm (by simp)).elim
    simpa [h] using h0.trans (le_tsum (f := fun k ↦ g k ω) 0)
  | coe t =>
    let k : ℕ := t / m
    have hkm : k * m ≤ t := by simpa [k, Nat.mul_comm] using Nat.div_mul_le_self t m
    have htk1 : t ≤ (k + 1) * m := by
      have hlt : t < t / m * m + m := Nat.lt_div_mul_add (a := t) hm_pos; dsimp [k]; nlinarith [hlt]
    have hle : ENNReal.ofReal (Real.exp (s * (t : ℝ))) ≤ g k ω := by
      dsimp [g]; rw [Set.indicator_of_mem (by simpa [h] using ENat.natCast_le_natCast.mpr hkm)]
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htk1) hs_pos.le))
    simpa [h] using hle.trans (le_tsum (f := fun j ↦ g j ω) k)
private lemma lintegral_ofReal_exp_le_of_block_decay {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) {τ : Ω → ℕ∞} (hτ_meas : Measurable τ) {m : ℕ} (hm_pos : 0 < m)
    {K : ℝ} (hK_pos : 0 < K) {A : Set Ω}
    (hblock : ∀ k : ℕ, ∫⁻ ω in A, ({ω' | ((k * m : ℕ) : ℕ∞) ≤ τ ω'}).indicator 1 ω ∂P ≤
      ENNReal.ofReal K * ((2 : ℝ≥0∞)⁻¹) ^ k * P A)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 (Real.log 2 / m)) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (s * (τ ω).toENNReal.toReal)) ∂P ≤
      ENNReal.ofReal (K * Real.exp (s * (m : ℝ)) * (1 - Real.exp (s * (m : ℝ)) / 2)⁻¹) * P A := by
  have hexp_lt : Real.exp (s * (m : ℝ)) < 2 := by
    simpa [Real.exp_log zero_lt_two] using
      Real.exp_lt_exp.mpr ((lt_div_iff₀ (Nat.cast_pos.mpr hm_pos)).mp hs.2)
  let r : ℝ := Real.exp (s * (m : ℝ)) / 2; have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hsm : ∀ k : ℕ, MeasurableSet {ω' | ((k * m : ℕ) : ℕ∞) ≤ τ ω'} := fun k ↦
    (Set.to_countable (Set.Ici ((k * m : ℕ) : ℕ∞))).measurableSet.preimage hτ_meas
  let g : ℕ → Ω → ℝ≥0∞ := fun k ↦ ({ω' | ((k * m : ℕ) : ℕ∞) ≤ τ ω'}).indicator
    (fun _ ↦ ENNReal.ofReal (Real.exp (s * (((k + 1) * m : ℕ) : ℝ))))
  calc ∫⁻ ω in A, ENNReal.ofReal (Real.exp (s * (τ ω).toENNReal.toReal)) ∂P
      ≤ ∫⁻ ω in A, ∑' k : ℕ, g k ω ∂P :=
        lintegral_mono fun ω ↦ ofReal_exp_mul_le_tsum τ hm_pos hs.1 ω
    _ = ∑' k : ℕ, ENNReal.ofReal (Real.exp (s * (((k + 1) * m : ℕ) : ℝ))) *
          ∫⁻ ω in A, ({ω' | ((k * m : ℕ) : ℕ∞) ≤ τ ω'}).indicator 1 ω ∂P := by
        dsimp only [g]
        rw [lintegral_tsum fun k ↦ (measurable_const.indicator (hsm k)).aemeasurable]
        refine tsum_congr fun k ↦ ?_
        rw [show ({ω' | ((k * m : ℕ) : ℕ∞) ≤ τ ω'}).indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp (s * (((k + 1) * m : ℕ) : ℝ)))) = fun ω ↦
            ENNReal.ofReal (Real.exp (s * (((k + 1) * m : ℕ) : ℝ))) *
              ({ω' | ((k * m : ℕ) : ℕ∞) ≤ τ ω'}).indicator 1 ω from funext fun ω ↦ by
                by_cases hω : ω ∈ {ω' | ((k * m : ℕ) : ℕ∞) ≤ τ ω'} <;> simp [Set.indicator],
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (s * (((k + 1) * m : ℕ) : ℝ))) *
          (ENNReal.ofReal K * ((2 : ℝ≥0∞)⁻¹) ^ k * P A) :=
        tsum_le_tsum fun k ↦ by gcongr; exact hblock k
    _ = (ENNReal.ofReal K * ENNReal.ofReal (Real.exp (s * (m : ℝ))) *
          ∑' k : ℕ, ENNReal.ofReal (r ^ k)) * P A := by
        simp_rw [fun k : ℕ ↦ show ENNReal.ofReal (Real.exp (s * (((k + 1) * m : ℕ) : ℝ))) *
            (ENNReal.ofReal K * ((2 : ℝ≥0∞)⁻¹) ^ k * P A) = (ENNReal.ofReal K *
            ENNReal.ofReal (Real.exp (s * (m : ℝ))) * ENNReal.ofReal (r ^ k)) * P A by
          rw [show ((2 : ℝ≥0∞)⁻¹) ^ k = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) by
              rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
                ENNReal.ofReal_ofNat],
            show Real.exp (s * (((k + 1) * m : ℕ) : ℝ)) = Real.exp (s * (m : ℝ)) *
                (Real.exp (s * (m : ℝ))) ^ k by
              rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring,
            ENNReal.ofReal_mul (Real.exp_pos _).le,
            show r ^ k = Real.exp (s * (m : ℝ)) ^ k * (2 : ℝ)⁻¹ ^ k from mul_pow _ _ k,
            ENNReal.ofReal_mul (pow_nonneg (Real.exp_pos _).le k)]; ring,
          ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (K * Real.exp (s * (m : ℝ)) * (1 - r)⁻¹) * P A := by
        rw [tsum_ennreal_ofReal_pow_lt_one hr0 hr1, mul_assoc (ENNReal.ofReal K),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hK_pos.le, mul_assoc]
private lemma lintegral_ofReal_pow_le_of_exp_moment {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) {f : Ω → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    {A : Set Ω} {s C₀ : ℝ} (hs : 0 < s)
    (hexp : ∫⁻ ω in A, ENNReal.ofReal (Real.exp (s * f ω)) ∂P ≤ ENNReal.ofReal C₀ * P A) (p : ℕ) :
    ∫⁻ ω in A, ENNReal.ofReal (f ω ^ p) ∂P ≤
      ENNReal.ofReal (((p.factorial : ℝ) / s ^ p) * C₀) * P A := by
  have hfac : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hsp : 0 < s ^ p := pow_pos hs p; have hpt : ∀ ω : Ω, ENNReal.ofReal (f ω ^ p) ≤
      ENNReal.ofReal ((p.factorial : ℝ) / s ^ p) * ENNReal.ofReal (Real.exp (s * f ω)) := fun ω ↦ by
    have hsf : 0 ≤ s * f ω := mul_nonneg hs.le (hf_nn ω)
    have hterm : (s * f ω) ^ p / (p.factorial : ℝ) ≤ Real.exp (s * f ω) :=
      (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hsf i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self p))).trans (Real.sum_le_exp_of_nonneg hsf (p + 1))
    rw [mul_pow, div_le_iff₀ hfac] at hterm; rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      calc f ω ^ p = (s ^ p)⁻¹ * (s ^ p * f ω ^ p) := by field_simp
        _ ≤ (s ^ p)⁻¹ * (Real.exp (s * f ω) * p.factorial) := by gcongr
        _ = ((p.factorial : ℝ) / s ^ p) * Real.exp (s * f ω) := by ring)
  calc ∫⁻ ω in A, ENNReal.ofReal (f ω ^ p) ∂P
      ≤ ∫⁻ ω in A, ENNReal.ofReal ((p.factorial : ℝ) / s ^ p) *
          ENNReal.ofReal (Real.exp (s * f ω)) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal ((p.factorial : ℝ) / s ^ p) *
          ∫⁻ ω in A, ENNReal.ofReal (Real.exp (s * f ω)) ∂P := lintegral_const_mul _
            (ENNReal.continuous_ofReal.measurable.comp
              (Real.continuous_exp.measurable.comp (measurable_const.mul hf_meas)))
    _ ≤ ENNReal.ofReal ((p.factorial : ℝ) / s ^ p) * (ENNReal.ofReal C₀ * P A) := by gcongr
    _ = ENNReal.ofReal (((p.factorial : ℝ) / s ^ p) * C₀) * P A := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- **Iterated block survival bound for `returnTime`.** -/
theorem setLIntegral_indicator_mul_le_returnTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*}
    [MeasurableSpace V] [MeasurableSingletonClass V] {v : ℕ → Ω → V} (hv : Adapted ℱ v)
    {m : ℕ} (hm_pos : 0 < m) (hm : 2 * tHit P ℱ v ≤ (m : ℝ≥0∞)) {n : ℕ} (hn : 1 ≤ n)
    (y : V) (k : ℕ) {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    ∫⁻ ω in A, ({ω' | ((k * m : ℕ) : ℕ∞) ≤ returnTime v n y ω'}).indicator 1 ω ∂P ≤
        (tHit P ℱ v / (m : ℝ≥0∞)) ^ k * P A ∧
      (tHit P ℱ v / (m : ℝ≥0∞)) ^ k * P A ≤ ((2 : ℝ≥0∞)⁻¹) ^ k * P A := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hm_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  have hhalf : tHit P ℱ v / (m : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ :=
    (ENNReal.div_le_iff_le_mul (Or.inl hm0) (Or.inl hm_top)).mpr <| by
      calc tHit P ℱ v = (2 : ℝ≥0∞)⁻¹ * (2 * tHit P ℱ v) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ (2 : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞) := by gcongr
  refine ⟨?_, by have := pow_le_pow_left' hhalf k; gcongr⟩
  induction k with
  | zero =>
    rw [show {ω' : Ω | ((0 * m : ℕ) : ℕ∞) ≤ returnTime v n y ω'} = Set.univ from by ext; simp]
    simp only [Set.indicator_univ, Pi.one_apply, setLIntegral_one, pow_zero, one_mul]; rfl
  | succ k ih =>
    let E : Set Ω := {ω' | ((k * m : ℕ) : ℕ∞) ≤ returnTime v n y ω'}
    let E' : Set Ω := {ω' | (((k + 1) * m : ℕ) : ℕ∞) ≤ returnTime v n y ω'}
    let F : Set Ω := {ω' | (m : ℕ∞) ≤ returnTime v (n + k * m) y ω'}
    have hE_meas : MeasurableSet[ℱ (n + k * m)] E :=
      hv.measurableSet_coe_le_returnTime (measurableSet_singleton y) n (k * m)
    have hE'_meas : MeasurableSet E' := ℱ.le (n + (k + 1) * m) _
      (hv.measurableSet_coe_le_returnTime (measurableSet_singleton y) n ((k + 1) * m))
    have hF_meas : MeasurableSet F := ℱ.le (n + (k + 1) * m) _
      (hv.measurableSet_coe_le_returnTime_add_mul (measurableSet_singleton y) n k m)
    have hmul_step : (m : ℝ≥0∞) * P (A ∩ E') ≤ tHit P ℱ v * P (A ∩ E) := calc
      (m : ℝ≥0∞) * P (A ∩ E') ≤ (m : ℝ≥0∞) * P ((A ∩ E) ∩ F) :=
        mul_le_mul_right (measure_mono fun ω' hω' ↦ by
          have hs := coe_le_returnTime_add_mul_of_le (v := v) (n := n) (k := k) (m := m) hω'.2
          exact ⟨⟨hω'.1, hs.1⟩, hs.2⟩) _
      _ = ∫⁻ ω in A ∩ E, F.indicator (fun _ ↦ (m : ℝ≥0∞)) ω ∂P := by
          rw [lintegral_indicator hF_meas, Measure.restrict_restrict hF_meas,
            setLIntegral_const, Set.inter_comm F (A ∩ E), mul_comm]
      _ ≤ ∫⁻ ω in A ∩ E, (returnTime v (n + k * m) y ω).toENNReal ∂P := lintegral_mono fun ω ↦ by
          by_cases hω : ω ∈ F
          · rw [Set.indicator_of_mem hω, ← ENat.toENNReal_coe m]; exact ENat.toENNReal_mono hω
          · rw [Set.indicator_of_notMem hω]; exact zero_le
      _ ≤ tHit P ℱ v * P (A ∩ E) := setLIntegral_returnTime_le_tHit_mul P ℱ v
            (by omega : 1 ≤ n + k * m) y ((ℱ.mono (Nat.le_add_right n (k * m)) _ hA).inter hE_meas)
    have hE_ind : P (A ∩ E) = ∫⁻ ω in A, E.indicator 1 ω ∂P := by
      have hEm : MeasurableSet E := ℱ.le (n + k * m) _ hE_meas
      rw [lintegral_indicator hEm, Measure.restrict_restrict hEm]; simp [Set.inter_comm E A]
    rw [show ∫⁻ ω in A, E'.indicator 1 ω ∂P = P (A ∩ E') from by
      rw [lintegral_indicator hE'_meas, Measure.restrict_restrict hE'_meas]
      simp [Set.inter_comm E' A]]
    calc P (A ∩ E') ≤ (tHit P ℱ v * P (A ∩ E)) / (m : ℝ≥0∞) :=
          (ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl hm_top)).mpr (by rwa [mul_comm])
      _ ≤ (tHit P ℱ v / (m : ℝ≥0∞)) * ((tHit P ℱ v / (m : ℝ≥0∞)) ^ k * P A) := by
          rw [ENNReal.mul_div_right_comm, hE_ind]; gcongr
      _ = (tHit P ℱ v / (m : ℝ≥0∞)) ^ (k + 1) * P A := by rw [← mul_assoc, ← pow_succ']

/-- Uniform conditional exponential moments of `returnTime` under recurrent sampling. -/
theorem exists_exp_moment_returnTime {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {v : ℕ → Ω → V} (hrec : IsRecurrentSampling P ℱ v) :
    ∃ s₀ > (0 : ℝ), ∀ s ∈ Set.Ioo 0 s₀, ∃ C > (0 : ℝ), ∀ y : V, ∀ n : ℕ, 1 ≤ n →
      ∀ A : Set Ω, MeasurableSet[ℱ n] A →
        ∫⁻ ω in A, ENNReal.ofReal (Real.exp (s * (returnTime v n y ω).toENNReal.toReal)) ∂P ≤
          ENNReal.ofReal C * P A := by
  obtain ⟨m, hm_pos, hm_ge, _⟩ := exists_nat_block_ge_two_mul hrec.tHit_lt_top
  refine ⟨Real.log 2 / m, div_pos (Real.log_pos one_lt_two) (Nat.cast_pos.mpr hm_pos),
    fun s hs ↦ ?_⟩
  have hexp_lt : Real.exp (s * (m : ℝ)) < 2 := by
    simpa [Real.exp_log zero_lt_two] using
      Real.exp_lt_exp.mpr ((lt_div_iff₀ (Nat.cast_pos.mpr hm_pos)).mp hs.2)
  refine ⟨1 * Real.exp (s * (m : ℝ)) * (1 - Real.exp (s * (m : ℝ)) / 2)⁻¹,
    mul_pos (mul_pos one_pos (Real.exp_pos _)) (inv_pos.mpr (by linarith)), fun y n hn A hA ↦
      lintegral_ofReal_exp_le_of_block_decay P (hrec.adapted.measurable_returnTime
        (measurableSet_singleton y) n) hm_pos zero_lt_one (fun k ↦ by
          have hb :=
            setLIntegral_indicator_mul_le_returnTime P ℱ hrec.adapted hm_pos hm_ge hn y k hA
          simpa using hb.1.trans hb.2) hs⟩

/-- Uniform conditional polynomial moments of `returnTime` under recurrent sampling. -/
theorem exists_pow_moment_returnTime {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {v : ℕ → Ω → V} (hrec : IsRecurrentSampling P ℱ v) (p : ℕ) :
    ∃ C > (0 : ℝ), ∀ y : V, ∀ n : ℕ, 1 ≤ n → ∀ A : Set Ω, MeasurableSet[ℱ n] A →
      ∫⁻ ω in A, ENNReal.ofReal ((returnTime v n y ω).toENNReal.toReal ^ p) ∂P ≤
        ENNReal.ofReal C * P A := by
  obtain ⟨s₀, hs₀, hexp⟩ := exists_exp_moment_returnTime P ℱ hrec
  let s : ℝ := s₀ / 2; have hs : s ∈ Set.Ioo 0 s₀ := ⟨half_pos hs₀, half_lt_self hs₀⟩
  obtain ⟨C₀, _, hC₀_bound⟩ := hexp s hs; have hC_pos : 0 < ((p.factorial : ℝ) / s ^ p) * C₀ := by
    have hfac : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    have hs_pos : 0 < s := hs.1; positivity
  refine ⟨((p.factorial : ℝ) / s ^ p) * C₀, hC_pos, fun y n hn A hA ↦
    lintegral_ofReal_pow_le_of_exp_moment P
      ((measurable_of_countable (fun t : ℕ∞ ↦ t.toENNReal.toReal)).comp
        (hrec.adapted.measurable_returnTime (measurableSet_singleton y) n))
      (fun _ ↦ ENNReal.toReal_nonneg) hs.1 (hC₀_bound y n hn A hA) p⟩

private lemma real_add_two_mul_card_mul_inv_pow_le_logb {d k₀ : ℕ} (hd : 1 ≤ d)
    (hx : (k₀ : ℝ) - Real.logb 2 d ∈ Set.Icc 0 1) :
    (k₀ : ℝ) + 2 * (d : ℝ) * (2 : ℝ)⁻¹ ^ k₀ ≤ Real.logb 2 (4 * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; norm_num
  have hlog_add : Real.logb 2 (4 * (d : ℝ)) = Real.logb 2 d + 2 := by
    rw [Real.logb_mul (by norm_num) hd_pos.ne', h4, add_comm]
  have hpow : (d : ℝ) * (2 : ℝ)⁻¹ ^ k₀ = (2 : ℝ) ^ (-((k₀ : ℝ) - Real.logb 2 d)) := by
    have hd_rpow : (d : ℝ) = (2 : ℝ) ^ (Real.logb 2 d) :=
      (Real.rpow_logb zero_lt_two (by norm_num) hd_pos).symm
    have hinv_rpow : (2 : ℝ)⁻¹ ^ k₀ = (2 : ℝ) ^ (-(k₀ : ℝ)) := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
    conv_lhs => rw [hd_rpow, hinv_rpow, ← Real.rpow_add zero_lt_two]
    congr 1; ring
  rw [hlog_add, mul_assoc, hpow]; linarith [rpow_neg_le_one_sub_half hx]

/-- Logarithmic cover-time upper bound `tCov ≤ (2 * tHit + 1) * log₂(4 |V|)`. -/
theorem tCov_le_mul_logb {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {v : ℕ → Ω → V} (hv : Adapted ℱ v) :
    tCov P ℱ v ≤
      (2 * tHit P ℱ v + 1) * ENNReal.ofReal (Real.logb 2 (4 * (Fintype.card V : ℝ))) := by
  have hd_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hlog_pos : 0 < Real.logb 2 (4 * (Fintype.card V : ℝ)) := Real.logb_pos one_lt_two (by
    have : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr hd_pos; linarith)
  rcases eq_or_ne (tHit P ℱ v) ⊤ with htop | hfin
  · rw [htop]; simp [(ENNReal.ofReal_pos.mpr hlog_pos).ne']
  obtain ⟨m, hm_pos, hm_ge, _⟩ := exists_nat_block_ge_two_mul (lt_top_iff_ne_top.mpr hfin)
  let d : ℕ := Fintype.card V; let k₀ : ℕ := max 1 (Nat.ceil (Real.logb 2 d))
  have hk₀1 : 1 ≤ k₀ := le_max_left _ _; have hx_mem : (k₀ : ℝ) - Real.logb 2 d ∈ Set.Icc 0 1 := by
    rcases eq_or_lt_of_le hd_pos with hd1 | hd2
    · have hlog1 : Real.logb 2 (d : ℝ) = 0 := by simp [d, hd1]
      simp [show k₀ = 1 by simp [k₀, hlog1], hlog1]
    · have h1_log : 1 ≤ Real.logb 2 (d : ℝ) := by
        rw [← Real.logb_self_eq_one one_lt_two]; exact div_le_div_of_nonneg_right
          (Real.log_le_log zero_lt_two (Nat.cast_le.mpr hd2)) (Real.log_pos one_lt_two).le
      rw [show k₀ = Nat.ceil (Real.logb 2 (d : ℝ)) from
        max_eq_right (Nat.one_le_ceil_iff.mpr (by linarith))]
      exact ⟨sub_nonneg.mpr (Nat.le_ceil _),
        sub_le_iff_le_add'.mpr (Nat.ceil_lt_add_one (by linarith)).le⟩
  have hreal_bound := real_add_two_mul_card_mul_inv_pow_le_logb hd_pos hx_mem
  refine iSup_le fun n ↦ iSup_le fun hn ↦ sInf_le fun A hA ↦ ?_
  let τ : Ω → WithTop ℕ := fun ω ↦ coverAfter v Set.univ (n + 1) ω - WithTop.some n
  have hτ_meas : Measurable τ := (measurable_of_countable (fun t : WithTop ℕ ↦
    t - WithTop.some n)).comp (Adapted.isStoppingTime_coverAfter_of_finite
      (f := Filtration.const ℕ mΩ le_rfl) (fun k ↦ hv.measurable (i := k)) Set.finite_univ
      (n := n + 1)).measurable'
  let N₀ : ℕ := k₀ * m - 1; have hN₀ : N₀ + 1 = k₀ * m := by
    have : 1 ≤ k₀ * m := Nat.succ_le_of_lt (Nat.mul_pos hk₀1 hm_pos); omega
  let f : ℕ → ℝ≥0∞ := fun i ↦ (P.restrict A) {ω | ((i + 1 : ℕ) : WithTop ℕ) ≤ τ ω}
  have hhead : ∑ i ∈ Finset.range N₀, f i ≤ (k₀ : ℝ≥0∞) * (m : ℝ≥0∞) * P A :=
    (Finset.sum_le_sum fun i _ ↦ by
      dsimp [f]; rw [Measure.restrict_apply' (ℱ.le n _ hA)]
      exact measure_mono Set.inter_subset_right
      : ∑ i ∈ Finset.range N₀, f i ≤ ∑ _i ∈ Finset.range N₀, P A).trans <| by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc (N₀ : ℝ≥0∞) * P A ≤ (k₀ * m : ℕ) * P A := by gcongr; exact Nat.sub_le _ _
          _ = (k₀ : ℝ≥0∞) * (m : ℝ≥0∞) * P A := by push_cast; rfl
  let e : ℕ × Fin m ≃ ℕ :=
    { toFun := fun p ↦ p.1 * m + p.2.1, invFun := fun j ↦ (j / m, ⟨j % m, Nat.mod_lt j hm_pos⟩)
      left_inv := fun ⟨k', r, hr⟩ ↦ by
        have hm : k' * m + r = r + m * k' := by rw [Nat.mul_comm, Nat.add_comm]
        ext <;> simp [hm, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt hr,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      right_inv := fun j ↦ by simpa [Nat.mul_comm] using Nat.div_add_mod j m }
  have hblock : ∀ k' : ℕ, (P.restrict A) {ω | (((k₀ + k') * m : ℕ) : WithTop ℕ) ≤ τ ω} ≤
      (d : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k₀ + k') * P A := fun k' ↦ by
    have hunion : {ω | (((k₀ + k') * m : ℕ) : WithTop ℕ) ≤ τ ω} =
        ⋃ y : V, {ω | (((k₀ + k') * m : ℕ) : ℕ∞) ≤ returnTime v n y ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      change (((k₀ + k') * m : ℕ) : ℕ∞) ≤ coverReturnTime v n ω ↔ _
      rw [coverReturnTime_eq_iSup_returnTime v n ω]
      refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ ↦ hy.trans (le_iSup (fun z ↦ returnTime v n z ω) y)⟩
      obtain ⟨y, hy⟩ := Finite.exists_max fun z : V ↦ returnTime v n z ω
      exact ⟨y, h.trans_eq (le_antisymm (iSup_le hy) (le_iSup (fun z ↦ returnTime v n z ω) y))⟩
    rw [hunion]; refine (measure_iUnion_le _).trans ?_; rw [tsum_fintype]
    refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq (by simp [d, mul_assoc] :
      ∑ _y : V, ((2 : ℝ≥0∞)⁻¹) ^ (k₀ + k') * P A = (d : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k₀ + k') * P A)
    have hb := setLIntegral_indicator_mul_le_returnTime P ℱ hv hm_pos hm_ge hn y (k₀ + k') hA
    rw [lintegral_indicator (ℱ.le (n + (k₀ + k') * m) _ (hv.measurableSet_coe_le_returnTime
      (measurableSet_singleton y) n ((k₀ + k') * m)))] at hb
    simpa using hb.1.trans hb.2
  have htail : ∑' j : ℕ, f (N₀ + j) ≤
      (m : ℝ≥0∞) * (2 * (d : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ k₀) * P A := by
    rw [← e.tsum_eq (f := fun j ↦ f (N₀ + j)), tsum_prod']
    calc ∑' k' : ℕ, ∑' r : Fin m, f (N₀ + (k' * m + r.1))
        = ∑' k' : ℕ, ∑ r : Fin m, f (N₀ + (k' * m + r.1)) := tsum_congr fun _ ↦ tsum_fintype _
      _ ≤ ∑' k' : ℕ, ∑ _r : Fin m, (d : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k₀ + k') * P A :=
          tsum_le_tsum fun k' ↦ Finset.sum_le_sum fun r _ ↦ (measure_mono fun ω hω ↦ by
            have hle : (k₀ + k') * m ≤ N₀ + (k' * m + r.1) + 1 := by rw [Nat.add_mul, ← hN₀]; omega
            exact (WithTop.coe_le_coe.mpr hle).trans hω).trans (hblock k')
      _ = (m : ℝ≥0∞) * ((d : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ k₀ * P A) *
            ∑' k' : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k' := by
          rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k' ↦ ?_
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, pow_add]; ring
      _ = (m : ℝ≥0∞) * (2 * (d : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ k₀) * P A := by
          rw [tsum_half_pow]; ring
  have hcomb : (k₀ : ℝ≥0∞) + 2 * (d : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ k₀ ≤
      ENNReal.ofReal (Real.logb 2 (4 * (d : ℝ))) := by
    refine (ENNReal.ofReal_le_ofReal hreal_bound).trans_eq' ?_
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  calc ∫⁻ ω in A, (coverReturnTime v n ω).toENNReal ∂P
      = (∑ i ∈ Finset.range N₀, f i) + ∑' j : ℕ, f (N₀ + j) :=
        (lintegral_toENNReal_eq_tsum_measure_ge_succ (P.restrict A) hτ_meas).trans
          (tsum_ennreal_eq_sum_add_tsum f N₀)
    _ ≤ (k₀ : ℝ≥0∞) * (m : ℝ≥0∞) * P A +
          (m : ℝ≥0∞) * (2 * (d : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ k₀) * P A := add_le_add hhead htail
    _ = (m : ℝ≥0∞) * ((k₀ : ℝ≥0∞) + 2 * (d : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ k₀) * P A := by ring
    _ ≤ (m : ℝ≥0∞) * ENNReal.ofReal (Real.logb 2 (4 * (d : ℝ))) * P A := by gcongr
    _ ≤ (2 * tHit P ℱ v + 1) * ENNReal.ofReal (Real.logb 2 (4 * (d : ℝ))) * P A := by gcongr
theorem IsRecurrentSampling.tCov_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {V : Type*} [Finite V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {v : ℕ → Ω → V}
    (hrec : IsRecurrentSampling P ℱ v) : tCov P ℱ v < ⊤ := by
  have := Fintype.ofFinite V
  exact (tCov_le_mul_logb P ℱ hrec.adapted).trans_lt (ENNReal.mul_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hrec.tHit_lt_top,
      ENNReal.one_lt_top⟩) ENNReal.ofReal_lt_top)
theorem IsRecurrentSampling.toReal_tCov_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {v : ℕ → Ω → V}
    (hrec : IsRecurrentSampling P ℱ v) : (tCov P ℱ v).toReal ≤
      (2 * (tHit P ℱ v).toReal + 1) * Real.logb 2 (4 * (Fintype.card V : ℝ)) := by
  have hlog_nn : 0 ≤ Real.logb 2 (4 * (Fintype.card V : ℝ)) := Real.logb_nonneg one_lt_two (by
    have : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos; linarith)
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hrec.tHit_lt_top.ne, ENNReal.one_ne_top⟩)
    ENNReal.ofReal_ne_top) (tCov_le_mul_logb P ℱ hrec.adapted)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      hrec.tHit_lt_top.ne) ENNReal.one_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hlog_nn] at hle
end MomentsAndCoverBound

/-! ### Summed and uniform-in-time bounds on `maxResidTime` -/

section MaxResidBounds
private lemma measurable_maxResidTime_real {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {v : ℕ → Ω → V} (hv : Adapted ℱ v) (n : ℕ) :
    Measurable fun ω ↦ (maxResidTime v n ω : ℝ) :=
  (measurable_of_countable _).comp ((hv.measurable_maxResidTime
    (fun y ↦ measurableSet_singleton y) n).mono (ℱ.le n) le_rfl)
private lemma integrable_maxResidTime_pow {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {v : ℕ → Ω → V} (hv : Adapted ℱ v)
    (n p : ℕ) : Integrable (fun ω ↦ (maxResidTime v n ω : ℝ) ^ p) P :=
  Integrable.of_bound ((measurable_maxResidTime_real hv n).pow_const p).aestronglyMeasurable
    ((n : ℝ) ^ p) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) p)]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) p
      by_cases hn : n = 0 <;> [simp [hn]; exact (maxResidTime_lt (v := v)
        (Nat.pos_of_ne_zero hn) ω).le])
/-- **Summed residual expectation bound in `ℝ≥0∞`.** -/
theorem sum_Icc_lintegral_maxResidTime_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] {v : ℕ → Ω → V}
    (hv : Adapted ℱ v) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ∫⁻ ω, (maxResidTime v n ω : ℝ≥0∞) ∂P ≤ (N : ℝ≥0∞) * tCov P ℱ v := by
  calc ∑ n ∈ Finset.Icc 1 N, ∫⁻ ω, (maxResidTime v n ω : ℝ≥0∞) ∂P
      = ∫⁻ ω, ∑ n ∈ Finset.Icc 1 N, (maxResidTime v n ω : ℝ≥0∞) ∂P :=
        (lintegral_finsetSum _ fun n _ ↦ (measurable_of_countable _).comp
          ((hv.measurable_maxResidTime (fun y ↦ measurableSet_singleton y) n).mono
            (ℱ.le n) le_rfl)).symm
    _ ≤ ∫⁻ ω, ∑ m ∈ Finset.Icc 1 N, (coverReturnTime v m ω).toENNReal ∂P :=
        lintegral_mono fun ω ↦ sum_Icc_maxResidTime_le_sum_Icc_coverReturnTime v N ω
    _ = ∑ m ∈ Finset.Icc 1 N, ∫⁻ ω, (coverReturnTime v m ω).toENNReal ∂P :=
        lintegral_finsetSum _ fun m _ ↦ (measurable_of_countable _).comp
          (measurable_coverReturnTime (fun k ↦ hv.measurable (i := k)) m)
    _ ≤ (N : ℝ≥0∞) * tCov P ℱ v := (Finset.sum_le_sum fun m hm ↦ (by
        simpa using setLIntegral_coverReturnTime_le_tCov_mul P ℱ v
          (Finset.mem_Icc.mp hm).1 MeasurableSet.univ)).trans_eq (by simp)
/-- **Summed residual expectation bound in `ℝ`.** -/
theorem sum_Icc_integral_maxResidTime_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] {v : ℕ → Ω → V}
    (hrec : IsRecurrentSampling P ℱ v) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ∫ ω, (maxResidTime v n ω : ℝ) ∂P ≤ (N : ℝ) * (tCov P ℱ v).toReal := by
  have hofReal : ∀ n : ℕ, ENNReal.ofReal (∫ ω, (maxResidTime v n ω : ℝ) ∂P) =
      ∫⁻ ω, (maxResidTime v n ω : ℝ≥0∞) ∂P := fun n ↦ by
    have hint : Integrable (fun ω ↦ (maxResidTime v n ω : ℝ)) P := by
      simpa using integrable_maxResidTime_pow P hrec.adapted n 1
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg N) ENNReal.toReal_nonneg)).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)]
  simp_rw [hofReal]; exact (sum_Icc_lintegral_maxResidTime_le P ℱ hrec.adapted N).trans_eq (by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal hrec.tCov_lt_top.ne])
/-- **Uniform exponential moments of `maxResidTime`.** -/
theorem IsRecurrentSampling.exists_exp_moment_maxResidTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {V : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {v : ℕ → Ω → V} (hrec : IsRecurrentSampling P ℱ v) :
    ∃ s₀ > (0 : ℝ), ∀ s ∈ Set.Ioo 0 s₀, ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * (maxResidTime v n ω : ℝ))) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨m, hm_pos, hm_ge, _⟩ := exists_nat_block_ge_two_mul hrec.tHit_lt_top
  refine ⟨Real.log 2 / m, div_pos (Real.log_pos one_lt_two) (Nat.cast_pos.mpr hm_pos),
    fun s hs ↦ ?_⟩
  have hexp_lt : Real.exp (s * (m : ℝ)) < 2 := by
    simpa [Real.exp_log zero_lt_two] using
      Real.exp_lt_exp.mpr ((lt_div_iff₀ (Nat.cast_pos.mpr hm_pos)).mp hs.2)
  let d : ℝ := (Fintype.card V : ℝ); have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨d * Real.exp (s * (m : ℝ)) * (1 - Real.exp (s * (m : ℝ)) / 2)⁻¹,
    mul_pos (mul_pos hd_pos (Real.exp_pos _)) (inv_pos.mpr (by linarith)), fun n hn ↦ ?_⟩
  let τ : Ω → ℕ∞ := fun ω ↦ (maxResidTime v n ω : ℕ∞)
  have hτ_meas : Measurable τ := (measurable_of_countable _).comp
    ((hrec.adapted.measurable_maxResidTime (fun y ↦ measurableSet_singleton y) n).mono
      (ℱ.le n) le_rfl)
  have hblock : ∀ k : ℕ, ∫⁻ ω in Set.univ, ({ω' | ((k * m : ℕ) : ℕ∞) ≤ τ ω'}).indicator 1 ω ∂P ≤
      ENNReal.ofReal d * ((2 : ℝ≥0∞)⁻¹) ^ k * P Set.univ := fun k ↦ by
    rw [Measure.restrict_univ]; rcases eq_or_ne k 0 with rfl | hk0
    · calc ∫⁻ ω, ({ω' | ((0 * m : ℕ) : ℕ∞) ≤ τ ω'}).indicator 1 ω ∂P = P Set.univ := by simp
        _ ≤ ENNReal.ofReal d * ((2 : ℝ≥0∞)⁻¹) ^ 0 * P Set.univ := by
            rw [pow_zero, mul_one]; exact le_mul_of_one_le_left zero_le
              (ENNReal.one_le_ofReal.mpr (Nat.one_le_cast.mpr Fintype.card_pos))
    · have hkm1 : 1 ≤ k * m := Nat.succ_le_of_lt (Nat.mul_pos (Nat.pos_of_ne_zero hk0) hm_pos)
      by_cases hle_n : k * m ≤ n - 1
      · have hsub : {ω' | ((k * m : ℕ) : ℕ∞) ≤ τ ω'} ⊆
            ⋃ y : V, {ω' | ((k * m : ℕ) : ℕ∞) ≤ returnTime v (n - k * m) y ω'} := fun ω' hω' ↦ by
          obtain ⟨_, y, hy⟩ :=
            exists_le_returnTime_of_le_maxResidTime hkm1 (ENat.natCast_le_natCast.mp hω')
          exact Set.mem_iUnion.mpr ⟨y, (ENat.natCast_le_natCast.mpr (Nat.le_succ _)).trans hy⟩
        have hEm : MeasurableSet {ω' | ((k * m : ℕ) : ℕ∞) ≤ τ ω'} :=
          (Set.to_countable (Set.Ici ((k * m : ℕ) : ℕ∞))).measurableSet.preimage hτ_meas
        rw [lintegral_indicator hEm, Pi.one_def, setLIntegral_one]
        refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_); rw [tsum_fintype]
        refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq (by simp [d, ENNReal.ofReal_natCast] :
          ∑ _y : V, ((2 : ℝ≥0∞)⁻¹) ^ k * P Set.univ =
            ENNReal.ofReal d * ((2 : ℝ≥0∞)⁻¹) ^ k * P Set.univ)
        have hb := setLIntegral_indicator_mul_le_returnTime P ℱ hrec.adapted hm_pos hm_ge
          (by omega : 1 ≤ n - k * m) y k MeasurableSet.univ
        rw [lintegral_indicator (ℱ.le (n - k * m + k * m) _
          (hrec.adapted.measurableSet_coe_le_returnTime (measurableSet_singleton y)
            (n - k * m) (k * m)))] at hb
        simpa using hb.1.trans hb.2
      · have hemp : {ω' | ((k * m : ℕ) : ℕ∞) ≤ τ ω'} = ∅ := by
          ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun hω' ↦
            hle_n ((ENat.natCast_le_natCast.mp hω').trans (maxResidTime_le_sub_one hn ω'))
        change ∫⁻ ω, ({ω' | ((k * m : ℕ) : ℕ∞) ≤ τ ω'}).indicator 1 ω ∂P ≤ _; rw [hemp]; simp
  simpa [τ, Measure.restrict_univ, measure_univ, mul_one] using
    lintegral_ofReal_exp_le_of_block_decay P hτ_meas hm_pos hd_pos hblock hs
/-- **Uniform polynomial moments of `maxResidTime`.** -/
theorem IsRecurrentSampling.exists_pow_moment_maxResidTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {V : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {v : ℕ → Ω → V} (hrec : IsRecurrentSampling P ℱ v) (p : ℕ) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∫ ω, (maxResidTime v n ω : ℝ) ^ p ∂P ≤ C := by
  obtain ⟨s₀, hs₀, hexp⟩ := hrec.exists_exp_moment_maxResidTime
  let s : ℝ := s₀ / 2; have hs : s ∈ Set.Ioo 0 s₀ := ⟨half_pos hs₀, half_lt_self hs₀⟩
  obtain ⟨C₀, _, hC₀_bound⟩ := hexp s hs
  have hC_pos : 0 < ((p.factorial : ℝ) / s ^ p) * C₀ := by
    have hfac : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    have hs_pos : 0 < s := hs.1; positivity
  refine ⟨((p.factorial : ℝ) / s ^ p) * C₀, hC_pos, fun n _ ↦
    (ENNReal.ofReal_le_ofReal_iff hC_pos.le).mp ?_⟩
  have hpow := lintegral_ofReal_pow_le_of_exp_moment P (A := Set.univ)
    (measurable_maxResidTime_real hrec.adapted n) (fun _ ↦ Nat.cast_nonneg _) hs.1
    (by simpa [Measure.restrict_univ, measure_univ, mul_one] using hC₀_bound n ‹_›) p
  rw [Measure.restrict_univ, measure_univ, mul_one] at hpow
  rwa [ofReal_integral_eq_lintegral_ofReal (integrable_maxResidTime_pow P hrec.adapted n p)
    (ae_of_all _ fun _ ↦ pow_nonneg (Nat.cast_nonneg _) p)]
/-- **Uniform first- and second-moment bound on `maxResidTime`.** -/
theorem IsRecurrentSampling.exists_uniform_bound_maxResidTime_first_second
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {v : ℕ → Ω → V}
    (hrec : IsRecurrentSampling P ℱ v) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∫ ω, (maxResidTime v n ω : ℝ) ∂P + ∫ ω, (maxResidTime v n ω : ℝ) ^ 2 ∂P ≤ C := by
  obtain ⟨C₁, hC₁, hb₁⟩ := hrec.exists_pow_moment_maxResidTime 1
  obtain ⟨C₂, hC₂, hb₂⟩ := hrec.exists_pow_moment_maxResidTime 2
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun n hn ↦ add_le_add ?_ (hb₂ n hn)⟩
  simpa only [pow_one] using hb₁ n hn
end MaxResidBounds
/-! ### Non-vacuity and sharpness witnesses -/
section Witnesses
private def periodicShift (d : ℕ) [NeZero d] (n : ℕ) (ω : Fin d) : Fin d := ω + (n : Fin d)
private def periodicWait (d : ℕ) [NeZero d] (n : ℕ) (y ω : Fin d) : ℕ :=
  if y = periodicShift d n ω then d else (y - periodicShift d n ω).val
private lemma periodicWait_pos (d : ℕ) [NeZero d] (n : ℕ) (y ω : Fin d) :
    1 ≤ periodicWait d n y ω := by
  dsimp [periodicWait]; split_ifs with h
  exacts [NeZero.one_le, Nat.pos_of_ne_zero fun hv ↦ (sub_ne_zero.mpr h) (Fin.ext hv)]
private lemma periodicWait_le (d : ℕ) [NeZero d] (n : ℕ) (y ω : Fin d) :
    periodicWait d n y ω ≤ d := by
  dsimp [periodicWait]; split_ifs <;> [exact le_rfl; exact (y - periodicShift d n ω).isLt.le]
private lemma returnTime_periodicShift (d : ℕ) [NeZero d] (n : ℕ) (y ω : Fin d) :
    returnTime (periodicShift d) n y ω = (periodicWait d n y ω : ℕ∞) := by
  have hpos := periodicWait_pos d n y ω
  have hhit : periodicShift d (n + periodicWait d n y ω) ω = y := by
    dsimp [periodicWait]; split_ifs with h <;> dsimp [periodicShift]
    · rw [Nat.cast_add, ← add_assoc, Fin.natCast_self, add_zero]; exact h.symm
    · rw [Nat.cast_add, ← add_assoc, Fin.cast_val_eq_self, add_sub_cancel]
  have hmiss : ∀ j, 1 ≤ j → j < periodicWait d n y ω → periodicShift d (n + j) ω ≠ y :=
    fun j hj1 hjr hEq ↦ by
      have hfin : (j : Fin d) = y - periodicShift d n ω := by
        dsimp [periodicShift] at hEq ⊢; rw [Nat.cast_add, ← add_assoc] at hEq
        exact eq_sub_of_add_eq' hEq
      have hval : j = (y - periodicShift d n ω).val := by
        simpa [Fin.val_natCast, Nat.mod_eq_of_lt (hjr.trans_le (periodicWait_le d n y ω))] using
          congrArg Fin.val hfin
      dsimp [periodicWait] at hjr; split_ifs at hjr with h
      · rw [h, sub_self, Fin.val_zero] at hval; omega
      · rw [hval] at hjr; exact lt_irrefl _ hjr
  refine le_antisymm ((returnTime_le_coe_iff ..).mpr
    ⟨n + periodicWait d n y ω, ⟨by omega, le_rfl⟩, hhit⟩) ((coe_le_returnTime_iff ..).mpr ?_)
  intro j hj; simp only [Set.mem_Ico] at hj
  have hsub := hmiss (j - n) (by omega) (by omega); rwa [show n + (j - n) = j by omega] at hsub
private lemma setLIntegral_returnTime_periodicShift_le (d : ℕ) [NeZero d] (n : ℕ) (y : Fin d)
    (A : Set (Fin d)) :
    ∫⁻ ω in A, (returnTime (periodicShift d) n y ω).toENNReal ∂uniformOn (Set.univ : Set (Fin d)) ≤
      (d : ℝ≥0∞) * uniformOn (Set.univ : Set (Fin d)) A :=
  (lintegral_mono fun ω ↦ by
    rw [returnTime_periodicShift, ENat.toENNReal_coe]
    exact Nat.cast_le.mpr (periodicWait_le d n y ω)).trans_eq (setLIntegral_const _ _)
/-- **Deterministic periodic walk witness.** On `Fin d` (`[NeZero d]`), the shift walk
`ω ↦ ω + (n : Fin d)` satisfies `IsRecurrentSampling`. -/
theorem isRecurrentSampling_periodicWalk (d : ℕ) [NeZero d] :
    IsRecurrentSampling (uniformOn (Set.univ : Set (Fin d)))
      (Filtration.const ℕ (Fin.instMeasurableSpace d) le_rfl)
      (fun n (ω : Fin d) ↦ ω + (n : Fin d)) :=
  ⟨fun _ ↦ show Measurable[Fin.instMeasurableSpace d] _ from measurable_of_finite _,
    fun y ↦ ⟨d, fun n _ A _ ↦ setLIntegral_returnTime_periodicShift_le d n y A⟩⟩
/-- **Exact hitting time of the periodic walk.** For `d ≥ 1`, `tHit = d`. -/
theorem tHit_periodicWalk_eq (d : ℕ) [NeZero d] : tHit (uniformOn (Set.univ : Set (Fin d)))
      (Filtration.const ℕ (Fin.instMeasurableSpace d) le_rfl)
      (fun n (ω : Fin d) ↦ ω + (n : Fin d)) = (d : ℝ≥0∞) := by
  change tHit _ _ (periodicShift d) = _
  refine le_antisymm (iSup_le fun n ↦ iSup_le fun _ ↦ iSup_le fun y ↦
    sInf_le fun A _ ↦ setLIntegral_returnTime_periodicShift_le d n y A) ?_
  let μ := uniformOn (Set.univ : Set (Fin d))
  let ℱ := Filtration.const ℕ (Fin.instMeasurableSpace d) le_rfl
  have hpos : μ ({(0 : Fin d)} : Set (Fin d)) ≠ 0 := by
    rw [show μ = _ from rfl, uniformOn_univ, Measure.count_singleton]; simp [ENNReal.natCast_ne_top]
  have hle := setLIntegral_returnTime_le_tHit_mul μ ℱ (periodicShift d) le_rfl (1 : Fin d)
    (show MeasurableSet[Fin.instMeasurableSpace d] ({(0 : Fin d)} : Set (Fin d)) from
      measurableSet_singleton 0)
  have hval : returnTime (periodicShift d) 1 (1 : Fin d) 0 = (d : ℕ∞) := by
    rw [returnTime_periodicShift]; simp [periodicWait, periodicShift]
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, hval,
    ENat.toENNReal_coe, smul_eq_mul, mul_comm] at hle
  exact (ENNReal.mul_le_mul_iff_left hpos (measure_ne_top _ _)).mp hle
/-- **Exact target-weighted return time of the periodic walk under uniform `π`.** For `d ≥ 1`,
`tTarget = ENNReal.ofReal ((d + 1) / 2)`, strictly separating `tTarget < tHit` when `2 ≤ d`. -/
theorem tTarget_periodicWalk_uniform_eq (d : ℕ) [NeZero d] :
    tTarget (uniformOn (Set.univ : Set (Fin d)))
      (Filtration.const ℕ (Fin.instMeasurableSpace d) le_rfl)
      (fun n (ω : Fin d) ↦ ω + (n : Fin d)) (fun _ ↦ (d : ℝ)⁻¹) =
      ENNReal.ofReal (((d : ℝ) + 1) / 2) := by
  change tTarget _ _ (periodicShift d) _ = _
  let μ := uniformOn (Set.univ : Set (Fin d))
  let ℱ := Filtration.const ℕ (Fin.instMeasurableSpace d) le_rfl
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hsum_pt : ∀ (n : ℕ) (ω : Fin d), ∑ y : Fin d, ENNReal.ofReal ((d : ℝ)⁻¹) *
      (returnTime (periodicShift d) n y ω).toENNReal = ENNReal.ofReal (((d : ℝ) + 1) / 2) := by
    intro n ω
    have hbij : ∑ y : Fin d, (periodicWait d n y ω : ℝ) = ∑ k ∈ Finset.Icc 1 d, (k : ℝ) :=
      Finset.sum_bij (fun y _ ↦ periodicWait d n y ω)
        (fun y _ ↦ Finset.mem_Icc.mpr ⟨periodicWait_pos d n y ω, periodicWait_le d n y ω⟩)
        (fun y₁ _ y₂ _ heq ↦ sub_left_inj.mp <| by
          have hw : ∀ z : Fin d, (periodicWait d n z ω : Fin d) = z - periodicShift d n ω :=
            fun z ↦ by dsimp [periodicWait]; split_ifs with h <;> simp [h]
          rw [← hw y₁, ← hw y₂, heq])
        (fun k hk ↦ ⟨periodicShift d n ω + (k : Fin d), Finset.mem_univ _, by
          simp only [Finset.mem_Icc] at hk; rcases eq_or_lt_of_le hk.2 with rfl | hlt
          · simp [periodicWait]
          · have hne : periodicShift d n ω + (k : Fin d) ≠ periodicShift d n ω := fun h ↦ by
              have hval := congrArg Fin.val (by simpa using h : (k : Fin d) = 0)
              rw [Fin.val_natCast, Nat.mod_eq_of_lt hlt, Fin.val_zero] at hval; omega
            simp [periodicWait, hne, Nat.mod_eq_of_lt hlt]⟩) (fun _ _ ↦ rfl)
    have hsum_enn : ∑ y : Fin d, (returnTime (periodicShift d) n y ω).toENNReal =
        ENNReal.ofReal ((d : ℝ) * ((d : ℝ) + 1) / 2) :=
      ((Finset.sum_congr rfl fun y _ ↦ by
          rw [returnTime_periodicShift, ENat.toENNReal_coe, ENNReal.ofReal_natCast]).trans
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _).symm).trans <| by
        rw [hbij]; simpa using congrArg ENNReal.ofReal (sum_Icc_one_nat_add_eq 0 d)
    rw [← Finset.mul_sum, hsum_enn, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have hsum_A : ∀ (n : ℕ) (A : Set (Fin d)), ∑ y : Fin d, ENNReal.ofReal ((d : ℝ)⁻¹) * ∫⁻ ω in A,
        (returnTime (periodicShift d) n y ω).toENNReal ∂μ =
      ENNReal.ofReal (((d : ℝ) + 1) / 2) * μ A := fun n A ↦ by
    rw [Finset.sum_congr rfl fun y _ ↦ (lintegral_const_mul _ (measurable_of_finite _)).symm,
      ← lintegral_finsetSum _ (fun _ _ ↦ measurable_of_finite _)]
    simp_rw [hsum_pt n]; exact setLIntegral_const _ _
  refine le_antisymm (iSup_le fun n ↦ iSup_le fun _ ↦ sInf_le fun A _ ↦ (hsum_A n A).le) ?_
  have hle := setLIntegral_condTargetReturn_le μ ℱ (periodicShift d) (fun _ ↦ (d : ℝ)⁻¹)
    1 MeasurableSet.univ
  rw [hsum_A 1 Set.univ, measure_univ, mul_one, mul_one] at hle
  exact hle.trans (le_iSup_of_le 1 (le_iSup (fun _ ↦ condTargetReturnEssSup μ ℱ (periodicShift d)
    (fun _ ↦ (d : ℝ)⁻¹) 1) le_rfl))
/-- **Non-recurrent counterexample on `Bool`.** -/
theorem not_isRecurrentSampling_const_false :
    ¬ IsRecurrentSampling (Measure.dirac ()) (Filtration.const ℕ PUnit.instMeasurableSpace le_rfl)
      (fun (_ : ℕ) (_ : Unit) ↦ false) := fun h ↦ by
  obtain ⟨C, hC⟩ := h.cond_return_le true; have h1 := hC 1 le_rfl Set.univ MeasurableSet.univ
  have htop : returnTime (fun (_ : ℕ) (_ : Unit) ↦ false) 1 true () = ⊤ :=
    (returnTime_eq_top_iff _ 1 true ()).mpr fun _ _ ↦ by simp
  rw [Measure.restrict_univ, lintegral_dirac, htop, ENat.toENNReal_top, measure_univ, mul_one] at h1
  exact not_lt.mpr h1 ENNReal.coe_lt_top
/-- **Divergence of `tHit` for the non-recurrent `Bool` process.** -/
theorem tHit_const_false_eq_top :
    tHit (Measure.dirac ()) (Filtration.const ℕ PUnit.instMeasurableSpace le_rfl)
      (fun (_ : ℕ) (_ : Unit) ↦ false) = ⊤ := by
  rw [← top_le_iff]; have htop : returnTime (fun (_ : ℕ) (_ : Unit) ↦ false) 1 true () = ⊤ :=
    (returnTime_eq_top_iff _ 1 true ()).mpr fun _ _ ↦ by simp
  simpa [htop] using setLIntegral_returnTime_le_tHit_mul (Measure.dirac ())
    (Filtration.const ℕ PUnit.instMeasurableSpace le_rfl) (fun (_ : ℕ) (_ : Unit) ↦ false)
    le_rfl true MeasurableSet.univ
end Witnesses
end ProbabilityTheory
