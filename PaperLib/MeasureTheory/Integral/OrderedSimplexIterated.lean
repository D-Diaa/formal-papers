module

public import PaperLib.Analysis.SpecialFunctions.OrderedSimplexBeta
public import PaperLib.Probability.PointProcess.PoissonOrderStatistics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Iterated Interval Integrals, Simplex Fubini Equivalence, and Cauchy Repeated Integration

This module develops the Lebesgue integration theory on the open and closed ordered $k$-simplices
$\mathcal{O}_k(t) = \{y \in \mathbb{R}^k : 0 < y_0 < \dots < y_{k-1} < t\}$ and
$\overline{\mathcal{O}}_k(t) = \{y \in \mathbb{R}^k : 0 \le y_0 \le \dots \le y_{k-1} \le t\}$ for
Bochner-integrable functions taking values in a real Banach space $E$, proved under standard Lean
axioms:

1. **Simplex domain, Beta-domain bridge, and closed ordered simplex**:
   `ProbabilityTheory.orderedSimplex_eq_orderedSimplexBetaDomain` identifies `orderedSimplex k t`
   with `Real.orderedSimplexBetaDomain k t`. `ProbabilityTheory.closedOrderedSimplex k t` is
   compact, measurable, equals the closure of `orderedSimplex k t` when $t > 0$, and agrees with
   `orderedSimplex k t` up to a Lebesgue-null boundary for all $k \in \mathbb{N}$ and
   $t \in \mathbb{R}$.
2. **Recursive iterated interval integral**: `ProbabilityTheory.iterIntervalIntegral` defines the
   recursive integral $\int_0^t \int_0^{u_{k-1}} \cdots \int_0^{u_1} f(u_0, \dots, u_{k-1}) \,
   du_0 \cdots du_{k-1}$, together with congruence on `orderedSimplex k t`, scaling, constant
   evaluation $(t^k / k!) \cdot c$, and the norm bound $\|I_k(t, f)\| \le C\, t^k / k!$.
3. **Fubini equivalence and simplex volume**: for $t \ge 0$ and $f \in L^1(\mathcal{O}_k(t); E)$,
   `ProbabilityTheory.integral_orderedSimplex_eq_iterIntervalIntegral` identifies the $k$-fold
   volume integral over `orderedSimplex k t` with `iterIntervalIntegral k t f`, yielding linearity
   and the exact volume formula `ProbabilityTheory.orderedSimplex_volume` ($t^k / k!$).
4. **Time-reversal invariance, Cauchy's repeated integration formula, and simplex splitting**:
   `ProbabilityTheory.integral_orderedSimplex_rev` establishes invariance under
   $y \mapsto (t - y_{k-1}, \dots, t - y_0)$, yielding Cauchy's repeated integral formula
   `ProbabilityTheory.iterIntervalIntegral_first_coord`, and
   `ProbabilityTheory.integral_orderedSimplex_split` decomposes an integral over
   `orderedSimplex k t` across $[0, s]$ and $[s, t]$ for $0 \le s \le t$.

## Main declarations

* `ProbabilityTheory.orderedSimplex_eq_orderedSimplexBetaDomain`,
  `ProbabilityTheory.orderedSimplex_zero`, `ProbabilityTheory.orderedSimplex_empty_of_nonpos`,
  `ProbabilityTheory.orderedSimplex_mono`, `ProbabilityTheory.orderedSimplex_nonempty`.
* `ProbabilityTheory.closedOrderedSimplex`, `ProbabilityTheory.closedOrderedSimplex_def`,
  `ProbabilityTheory.mem_closedOrderedSimplex_iff`,
  `ProbabilityTheory.measurableSet_closedOrderedSimplex`,
  `ProbabilityTheory.isCompact_closedOrderedSimplex`,
  `ProbabilityTheory.closure_orderedSimplex_of_pos`,
  `ProbabilityTheory.orderedSimplex_ae_eq_closedOrderedSimplex`.
* `ProbabilityTheory.iterIntervalIntegral`, `ProbabilityTheory.iterIntervalIntegral_def`,
  `ProbabilityTheory.iterIntervalIntegral_zero`, `ProbabilityTheory.iterIntervalIntegral_succ`,
  `ProbabilityTheory.iterIntervalIntegral_one`, `ProbabilityTheory.iterIntervalIntegral_congr`,
  `ProbabilityTheory.iterIntervalIntegral_smul`, `ProbabilityTheory.iterIntervalIntegral_const`,
  `ProbabilityTheory.norm_iterIntervalIntegral_le`,
  `ProbabilityTheory.iterIntervalIntegral_last_coord`.
* `ProbabilityTheory.integrableOn_orderedSimplex_of_continuousOn`,
  `ProbabilityTheory.intervalIntegrable_iterIntervalIntegral`,
  `ProbabilityTheory.integral_orderedSimplex_eq_iterIntervalIntegral`,
  `ProbabilityTheory.iterIntervalIntegral_add`, `ProbabilityTheory.orderedSimplex_volume`,
  `ProbabilityTheory.volume_orderedSimplex`, `ProbabilityTheory.volume_closedOrderedSimplex`.
* `ProbabilityTheory.orderedSimplexRevEquiv`,
  `ProbabilityTheory.measurePreserving_orderedSimplexRevEquiv`,
  `ProbabilityTheory.integral_orderedSimplex_rev`, `ProbabilityTheory.iterIntervalIntegral_rev`,
  `ProbabilityTheory.iterIntervalIntegral_first_coord`,
  `ProbabilityTheory.iterIntervalIntegral_first_coord_real`,
  `ProbabilityTheory.integral_strictMono_Ioo_eq_orderedSimplex`,
  `ProbabilityTheory.integral_orderedSimplex_split`,
  `ProbabilityTheory.iterIntervalIntegral_split`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Simplex Domain, Beta-Domain Bridge, and Closed Ordered Simplex -/

section Domain

/-- The open ordered simplex `ProbabilityTheory.orderedSimplex k t` coincides with
`Real.orderedSimplexBetaDomain k t`. -/
theorem orderedSimplex_eq_orderedSimplexBetaDomain (k : ℕ) (t : ℝ) :
    orderedSimplex k t = Real.orderedSimplexBetaDomain k t := by
  ext y
  rw [mem_orderedSimplex_iff, Real.mem_orderedSimplexBetaDomain]
  constructor
  · rintro ⟨hsm, hIoo⟩
    exact ⟨fun i ↦ (hIoo i).1, fun i j hij ↦ hsm hij, fun i ↦ (hIoo i).2⟩
  · rintro ⟨h0, hsm, ht⟩
    exact ⟨fun _ _ hij ↦ hsm _ _ hij, fun i ↦ ⟨h0 i, ht i⟩⟩

/-- In dimension zero, `orderedSimplex 0 t` is the universal singleton set. -/
@[simp]
theorem orderedSimplex_zero (t : ℝ) : orderedSimplex 0 t = Set.univ := by
  ext y
  simp only [mem_orderedSimplex_iff, mem_univ, iff_true]
  exact ⟨fun a ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i⟩

/-- For positive dimension `k > 0` and nonpositive horizon `t ≤ 0`, `orderedSimplex k t` is
empty. -/
theorem orderedSimplex_empty_of_nonpos {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : t ≤ 0) :
    orderedSimplex k t = ∅ := by
  ext y
  simp only [mem_orderedSimplex_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ hy
  have h0 := hy ⟨0, hk⟩
  linarith [h0.1, h0.2]

/-- Monotonicity of `orderedSimplex k t` in the horizon parameter `t`. -/
theorem orderedSimplex_mono {k : ℕ} {s t : ℝ} (hst : s ≤ t) :
    orderedSimplex k s ⊆ orderedSimplex k t := by
  intro y hy
  rw [mem_orderedSimplex_iff] at hy ⊢
  exact ⟨hy.1, fun i ↦ ⟨(hy.2 i).1, (hy.2 i).2.trans_le hst⟩⟩

/-- For every dimension `k` and positive horizon `t > 0`, `orderedSimplex k t` is nonempty. -/
theorem orderedSimplex_nonempty (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (orderedSimplex k t).Nonempty := by
  refine ⟨fun i : Fin k ↦ ((i.1 + 1 : ℝ) / ((k : ℝ) + 1)) * t, mem_orderedSimplex_iff.2 ⟨?_, ?_⟩⟩
  · intro i j hij
    refine mul_lt_mul_of_pos_right ?_ ht
    exact div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hij) (by positivity)
  · intro i
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hnum_pos : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
    have hnum_lt : (i.1 : ℝ) + 1 < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.2
    exact ⟨mul_pos (div_pos hnum_pos hk1) ht,
      (mul_lt_mul_of_pos_right ((div_lt_one hk1).2 hnum_lt) ht).trans_eq (one_mul t)⟩

/-- The closed ordered $k$-simplex $\overline{\mathcal{O}}_k(t) =
\{y \in \mathbb{R}^k : (\forall i \le j,\, y_i \le y_j) \wedge \forall i,\, y_i \in [0, t]\}$. -/
def closedOrderedSimplex (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  {y | Monotone y ∧ ∀ i, y i ∈ Set.Icc 0 t}

/-- Defining equation for `ProbabilityTheory.closedOrderedSimplex`. -/
theorem closedOrderedSimplex_def (k : ℕ) (t : ℝ) :
    closedOrderedSimplex k t = {y | Monotone y ∧ ∀ i, y i ∈ Set.Icc 0 t} := by rfl

@[simp, grind =]
theorem mem_closedOrderedSimplex_iff {k : ℕ} {t : ℝ} {y : Fin k → ℝ} :
    y ∈ closedOrderedSimplex k t ↔ Monotone y ∧ ∀ i, y i ∈ Set.Icc 0 t := by rfl

/-- In dimension zero, `closedOrderedSimplex 0 t` is the universal singleton set. -/
@[simp]
theorem closedOrderedSimplex_zero (t : ℝ) : closedOrderedSimplex 0 t = Set.univ := by
  ext y
  simp only [mem_closedOrderedSimplex_iff, mem_univ, iff_true]
  exact ⟨fun a ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i⟩

/-- For positive dimension `k > 0` and negative horizon `t < 0`, `closedOrderedSimplex k t` is
empty. -/
theorem closedOrderedSimplex_empty_of_neg {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : t < 0) :
    closedOrderedSimplex k t = ∅ := by
  ext y
  simp only [mem_closedOrderedSimplex_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ hy
  have h0 := hy ⟨0, hk⟩
  linarith [h0.1, h0.2]

/-- The open ordered simplex is contained in the closed ordered simplex. -/
theorem orderedSimplex_subset_closedOrderedSimplex (k : ℕ) (t : ℝ) :
    orderedSimplex k t ⊆ closedOrderedSimplex k t := by
  intro y hy
  rw [mem_orderedSimplex_iff] at hy
  exact mem_closedOrderedSimplex_iff.2
    ⟨hy.1.monotone, fun i ↦ ⟨(hy.2 i).1.le, (hy.2 i).2.le⟩⟩

/-- The closed ordered simplex is contained in the cube $[0, t]^k$. -/
theorem closedOrderedSimplex_subset_pi_Icc (k : ℕ) (t : ℝ) :
    closedOrderedSimplex k t ⊆ Set.univ.pi (fun _ : Fin k ↦ Set.Icc 0 t) :=
  fun _ hy i _ ↦ (mem_closedOrderedSimplex_iff.1 hy).2 i

/-- The closed ordered simplex `closedOrderedSimplex k t` is closed in $\mathbb{R}^k$. -/
theorem isClosed_closedOrderedSimplex (k : ℕ) (t : ℝ) :
    IsClosed (closedOrderedSimplex k t) := by
  have heq : closedOrderedSimplex k t =
      (⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i ≤ j), {y : Fin k → ℝ | y i ≤ y j}) ∩
        (⋂ i : Fin k, {y : Fin k → ℝ | y i ∈ Set.Icc 0 t}) := by
    ext y
    simp only [mem_closedOrderedSimplex_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, Monotone]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply i) (continuous_apply j)
  · exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)

/-- The closed ordered simplex `closedOrderedSimplex k t` is Borel measurable in
$\mathbb{R}^k$. -/
theorem measurableSet_closedOrderedSimplex (k : ℕ) (t : ℝ) :
    MeasurableSet (closedOrderedSimplex k t) :=
  (isClosed_closedOrderedSimplex k t).measurableSet

/-- The closed ordered simplex `closedOrderedSimplex k t` is compact in $\mathbb{R}^k$. -/
theorem isCompact_closedOrderedSimplex (k : ℕ) (t : ℝ) :
    IsCompact (closedOrderedSimplex k t) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_closedOrderedSimplex k t) (closedOrderedSimplex_subset_pi_Icc k t)

/-- For every positive horizon $t > 0$, the closure of `orderedSimplex k t` in $\mathbb{R}^k$
equals `closedOrderedSimplex k t`. -/
theorem closure_orderedSimplex_of_pos (k : ℕ) {t : ℝ} (ht : 0 < t) :
    closure (orderedSimplex k t) = closedOrderedSimplex k t := by
  refine Subset.antisymm ?_ ?_
  · exact (isClosed_closedOrderedSimplex k t).closure_subset_iff.2
      (orderedSimplex_subset_closedOrderedSimplex k t)
  · intro y hy
    rw [mem_closedOrderedSimplex_iff] at hy
    obtain ⟨x₀, hx₀⟩ := orderedSimplex_nonempty k ht
    rw [mem_orderedSimplex_iff] at hx₀
    let seq : ℕ → Fin k → ℝ := fun n ↦
      (1 - ((n : ℝ) + 2)⁻¹) • y + ((n : ℝ) + 2)⁻¹ • x₀
    have hmem : ∀ n : ℕ, seq n ∈ orderedSimplex k t := by
      intro n
      have hε_pos : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
      have hε_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have h1ε_pos : 0 < 1 - ((n : ℝ) + 2)⁻¹ := sub_pos.2 hε_lt
      refine mem_orderedSimplex_iff.2 ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · have hyij : y i ≤ y j := hy.1 hij.le
        have hxij : x₀ i < x₀ j := hx₀.1 hij
        dsimp only [seq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
      · have hyi := hy.2 i
        have hxi := hx₀.2 i
        dsimp only [seq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact ⟨by nlinarith [hyi.1, hxi.1], by nlinarith [hyi.2, hxi.2]⟩
    have htend : Tendsto seq atTop (𝓝 y) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      have hlim : (1 - (0 : ℝ)) • y + (0 : ℝ) • x₀ = y := by simp
      rw [← hlim]
      exact (h1.smul tendsto_const_nhds).add (hinv.smul tendsto_const_nhds)
    exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

private lemma volume_coord_eq_const {k : ℕ} (i : Fin k) (c : ℝ) :
    volume {y : Fin k → ℝ | y i = c} = 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
    have hpre : e ⁻¹' (({c} : Set ℝ) ×ˢ Set.univ) = {y : Fin (k + 1) → ℝ | y i = c} := by
      ext y
      simp [e]
    have hm : MeasurableSet (({c} : Set ℝ) ×ˢ (Set.univ : Set (Fin k → ℝ))) :=
      (measurableSet_singleton c).prod MeasurableSet.univ
    rw [← hpre, hmp.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_coord_eq_coord {k : ℕ} {i j : Fin k} (hij : i < j) :
    volume {y : Fin k → ℝ | y i = y j} = 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    obtain ⟨j', hj'⟩ : ∃ j' : Fin k, i.succAbove j' = j :=
      Fin.exists_succAbove_eq hij.ne'
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm
    have hm : MeasurableSet {y : Fin (k + 1) → ℝ | y i = y j} :=
      measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
    rw [← hmp.measure_preimage hm.nullMeasurableSet,
      Measure.prod_apply_symm (e.symm.measurable hm)]
    refine (lintegral_congr fun z ↦ ?_).trans lintegral_zero
    have hsec : (fun u : ℝ ↦ (u, z)) ⁻¹' (e.symm ⁻¹' {y : Fin (k + 1) → ℝ | y i = y j}) =
        {z j'} := by
      ext u
      simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, e,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same, ← hj', Fin.insertNth_apply_succAbove]
    rw [hsec, Real.volume_singleton]

/-- The open and closed ordered simplices agree up to a Lebesgue-null set for every $k$ and
$t \in \mathbb{R}$. -/
theorem orderedSimplex_ae_eq_closedOrderedSimplex (k : ℕ) (t : ℝ) :
    orderedSimplex k t =ᵐ[volume] closedOrderedSimplex k t := by
  have hzero : volume (orderedSimplex k t \ closedOrderedSimplex k t) = 0 := by
    rw [sdiff_eq_empty.2 (orderedSimplex_subset_closedOrderedSimplex k t), measure_empty]
  have hdiff : closedOrderedSimplex k t \ orderedSimplex k t ⊆
      (⋃ i : Fin k, {y : Fin k → ℝ | y i = 0}) ∪
        ((⋃ i : Fin k, {y : Fin k → ℝ | y i = t}) ∪
          (⋃ p : {p : Fin k × Fin k // p.1 < p.2}, {y : Fin k → ℝ | y p.1.1 = y p.1.2})) := by
    intro y ⟨hcl, hnot⟩
    rw [mem_closedOrderedSimplex_iff] at hcl
    by_cases h0 : ∃ i : Fin k, y i = 0
    · obtain ⟨i, hi⟩ := h0
      exact Or.inl (mem_iUnion.2 ⟨i, hi⟩)
    · by_cases ht : ∃ i : Fin k, y i = t
      · obtain ⟨i, hi⟩ := ht
        exact Or.inr (Or.inl (mem_iUnion.2 ⟨i, hi⟩))
      · push Not at h0 ht
        have hIoo : ∀ i : Fin k, y i ∈ Set.Ioo 0 t := fun i ↦
          ⟨lt_of_le_of_ne (hcl.2 i).1 (Ne.symm (h0 i)), lt_of_le_of_ne (hcl.2 i).2 (ht i)⟩
        have hnotMono : ¬ StrictMono y := fun hsm ↦ hnot (mem_orderedSimplex_iff.2 ⟨hsm, hIoo⟩)
        simp only [StrictMono, not_forall, not_lt] at hnotMono
        obtain ⟨i, j, hij, hji⟩ := hnotMono
        exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨(i, j), hij⟩, le_antisymm (hcl.1 hij.le) hji⟩))
  have hnull : volume (closedOrderedSimplex k t \ orderedSimplex k t) = 0 := by
    refine measure_mono_null hdiff (measure_union_null (measure_iUnion_null fun i ↦ ?_) ?_)
    · exact volume_coord_eq_const i 0
    · exact measure_union_null (measure_iUnion_null fun i ↦ volume_coord_eq_const i t)
        (measure_iUnion_null fun p ↦ volume_coord_eq_coord p.2)
  exact ae_eq_set.2 ⟨hzero, hnull⟩

/-- Set integrals over `closedOrderedSimplex k t` and `orderedSimplex k t` coincide. -/
theorem setIntegral_closedOrderedSimplex_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) (t : ℝ) (f : (Fin k → ℝ) → E) :
    ∫ y in closedOrderedSimplex k t, f y = ∫ y in orderedSimplex k t, f y :=
  setIntegral_congr_set (orderedSimplex_ae_eq_closedOrderedSimplex k t).symm

/-- Integrability on `closedOrderedSimplex k t` is equivalent to integrability on
`orderedSimplex k t`. -/
theorem integrableOn_closedOrderedSimplex_iff {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} {t : ℝ} {f : (Fin k → ℝ) → E} :
    IntegrableOn f (closedOrderedSimplex k t) ↔ IntegrableOn f (orderedSimplex k t) :=
  integrableOn_congr_set_ae (orderedSimplex_ae_eq_closedOrderedSimplex k t).symm

end Domain

/-! ### Recursive Iterated Interval Integral -/

section IterIntervalIntegral

/-- Recursive iterated interval integral over the ordered simplex: `iterIntervalIntegral 0 t f =
f Fin.elim0` and `iterIntervalIntegral (k + 1) t f = ∫ u in (0 : ℝ)..t, iterIntervalIntegral k u
(fun x ↦ f (Fin.snoc x u))`. -/
def iterIntervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (k : ℕ) → ℝ → ((Fin k → ℝ) → E) → E
  | 0, _, f => f Fin.elim0
  | k + 1, t, f => ∫ u in (0 : ℝ)..t, iterIntervalIntegral k u (fun x ↦ f (Fin.snoc x u))

/-- Defining equation for `ProbabilityTheory.iterIntervalIntegral`. -/
theorem iterIntervalIntegral_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (t : ℝ) (f : (Fin k → ℝ) → E) :
    iterIntervalIntegral k t f =
      @Nat.casesOn (fun n ↦ ((Fin n → ℝ) → E) → E) k (fun g ↦ g Fin.elim0)
        (fun m g ↦ ∫ u in (0 : ℝ)..t, iterIntervalIntegral m u (fun x ↦ g (Fin.snoc x u))) f := by
  cases k <;> rfl

/-- Zero-dimensional base case of `ProbabilityTheory.iterIntervalIntegral`. -/
@[simp]
theorem iterIntervalIntegral_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (f : (Fin 0 → ℝ) → E) :
    iterIntervalIntegral 0 t f = f Fin.elim0 := by rfl

/-- Recursive step of `ProbabilityTheory.iterIntervalIntegral`. -/
@[simp]
theorem iterIntervalIntegral_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (t : ℝ) (f : (Fin (k + 1) → ℝ) → E) :
    iterIntervalIntegral (k + 1) t f =
      ∫ u in (0 : ℝ)..t, iterIntervalIntegral k u (fun x ↦ f (Fin.snoc x u)) := by rfl

/-- One-dimensional specialization of `ProbabilityTheory.iterIntervalIntegral`. -/
theorem iterIntervalIntegral_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (f : (Fin 1 → ℝ) → E) :
    iterIntervalIntegral 1 t f = ∫ u in (0 : ℝ)..t, f (fun _ ↦ u) := by
  rw [iterIntervalIntegral_succ]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [iterIntervalIntegral_zero, show Fin.snoc Fin.elim0 u = fun _ ↦ u from by
    funext i
    have hi : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
    rw [hi, Fin.snoc_last]]

private lemma finSnoc_mem_orderedSimplex_iff {k : ℕ} {t u : ℝ} {x : Fin k → ℝ} :
    Fin.snoc x u ∈ orderedSimplex (k + 1) t ↔ u ∈ Set.Ioo 0 t ∧ x ∈ orderedSimplex k u := by
  simp only [mem_orderedSimplex_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨hsm, hIoo⟩
    have hu : 0 < u ∧ u < t := by simpa [Fin.snoc_last] using hIoo (Fin.last k)
    refine ⟨hu, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simpa [Fin.snoc_castSucc] using hsm (Fin.castSucc_lt_castSucc_iff.2 hij)
    · have h0 := (hIoo i.castSucc).1
      have hlt := hsm (Fin.castSucc_lt_last i)
      rw [Fin.snoc_castSucc] at h0 hlt
      rw [Fin.snoc_last] at hlt
      exact ⟨h0, hlt⟩
  · rintro ⟨hu, hsm, hIoo⟩
    refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
    · induction a using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge (Fin.le_last b) hab)
      | cast i =>
        induction b using Fin.lastCases with
        | last => simpa [Fin.snoc_castSucc, Fin.snoc_last] using (hIoo i).2
        | cast j =>
          simpa [Fin.snoc_castSucc] using hsm (Fin.castSucc_lt_castSucc_iff.1 hab)
    · induction a using Fin.lastCases with
      | last => simpa [Fin.snoc_last] using hu
      | cast i => simpa [Fin.snoc_castSucc] using ⟨(hIoo i).1, (hIoo i).2.trans hu.2⟩

/-- Congruence of `iterIntervalIntegral` for functions agreeing on `orderedSimplex k t` when
$t \ge 0$. -/
theorem iterIntervalIntegral_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {t : ℝ} (ht : 0 ≤ t) {f g : (Fin k → ℝ) → E}
    (hfg : Set.EqOn f g (orderedSimplex k t)) :
    iterIntervalIntegral k t f = iterIntervalIntegral k t g := by
  induction k generalizing t with
  | zero =>
    simp only [iterIntervalIntegral_zero]
    exact hfg (by simp)
  | succ k ih =>
    simp only [iterIntervalIntegral_succ, intervalIntegral.integral_of_le ht,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ih hu.1.le fun x hx ↦ ?_
    exact hfg (finSnoc_mem_orderedSimplex_iff.2 ⟨hu, hx⟩)

/-- Scalar homogeneity of `iterIntervalIntegral`. -/
theorem iterIntervalIntegral_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (t : ℝ) (c : ℝ) (f : (Fin k → ℝ) → E) :
    iterIntervalIntegral k t (fun y ↦ c • f y) = c • iterIntervalIntegral k t f := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    simp only [iterIntervalIntegral_succ]
    simp_rw [ih]
    exact intervalIntegral.integral_smul c _

/-- Exact evaluation of `iterIntervalIntegral` on a constant function $y \mapsto c$ for every
$t \in \mathbb{R}$. -/
theorem iterIntervalIntegral_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k : ℕ) (t : ℝ) (c : E) :
    iterIntervalIntegral k t (fun _ ↦ c) = (t ^ k / (k.factorial : ℝ)) • c := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    simp only [iterIntervalIntegral_succ]
    simp_rw [ih]
    rw [intervalIntegral.integral_smul_const]
    have hpow : ∫ u in (0 : ℝ)..t, u ^ k / (k.factorial : ℝ) =
        t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
        div_div, mul_comm ((k : ℝ) + 1), Nat.factorial_succ]
      push_cast
      ring
    rw [hpow]

/-- Norm bound for `iterIntervalIntegral`: if $t \ge 0$, $C \ge 0$, and $\|f(y)\| \le C$ on
`orderedSimplex k t`, then $\|I_k(t, f)\| \le C\, t^k / k!$. -/
theorem norm_iterIntervalIntegral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {t : ℝ} (ht : 0 ≤ t) {f : (Fin k → ℝ) → E} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ y ∈ orderedSimplex k t, ‖f y‖ ≤ C) :
    ‖iterIntervalIntegral k t f‖ ≤ C * (t ^ k / (k.factorial : ℝ)) := by
  induction k generalizing t with
  | zero =>
    simpa using hf Fin.elim0 (by simp)
  | succ k ih =>
    rw [iterIntervalIntegral_succ]
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
    let g : ℝ → ℝ := fun u ↦ ‖iterIntervalIntegral k u (fun x ↦ f (Fin.snoc x u))‖
    by_cases hint : IntervalIntegrable g volume 0 t
    · have hbound : ∀ u ∈ Set.Ioo 0 t, g u ≤ C * (u ^ k / (k.factorial : ℝ)) := by
        intro u hu
        exact ih hu.1.le fun x hx ↦ hf (Fin.snoc x u) (finSnoc_mem_orderedSimplex_iff.2 ⟨hu, hx⟩)
      have hrhs_int : IntervalIntegrable (fun u : ℝ ↦ C * (u ^ k / (k.factorial : ℝ)))
          volume 0 t :=
        (by fun_prop : Continuous fun u : ℝ ↦ C * (u ^ k / (k.factorial : ℝ))).intervalIntegrable
          0 t
      have hmono : ∫ u in (0 : ℝ)..t, g u ≤
          ∫ u in (0 : ℝ)..t, C * (u ^ k / (k.factorial : ℝ)) := by
        rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo hbound
        · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).1 hint
        · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).1 hrhs_int
      refine hmono.trans_eq ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow,
        zero_pow (Nat.succ_ne_zero k), sub_zero, div_div, mul_comm ((k : ℝ) + 1),
        Nat.factorial_succ]
      push_cast
      ring
    · change ∫ u in (0 : ℝ)..t, g u ≤ _
      rw [intervalIntegral.integral_undef hint]
      exact mul_nonneg hC (div_nonneg (pow_nonneg ht (k + 1)) (Nat.cast_nonneg _))

/-- Evaluation of `iterIntervalIntegral` on a function depending only on the last coordinate
$y_m$. -/
theorem iterIntervalIntegral_last_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (m : ℕ) (t : ℝ) (g : ℝ → E) :
    iterIntervalIntegral (m + 1) t (fun y ↦ g (y (Fin.last m))) =
      ∫ u in (0 : ℝ)..t, (u ^ m / (m.factorial : ℝ)) • g u := by
  rw [iterIntervalIntegral_succ]
  congr 1
  funext u
  simp_rw [Fin.snoc_last]
  exact iterIntervalIntegral_const m u (g u)

/-- Factoring out a scalar weight depending on the last coordinate in `iterIntervalIntegral`. -/
theorem iterIntervalIntegral_last_coord_factor {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) (t : ℝ) (g : ℝ → ℝ) (h : (Fin k → ℝ) → E) :
    iterIntervalIntegral (k + 1) t
        (fun y ↦ g (y (Fin.last k)) • h (fun i : Fin k ↦ y i.castSucc)) =
      ∫ u in (0 : ℝ)..t, g u • iterIntervalIntegral k u h := by
  rw [iterIntervalIntegral_succ]
  congr 1
  funext u
  simp_rw [Fin.snoc_last, Fin.snoc_castSucc]
  exact iterIntervalIntegral_smul k u (g u) h

end IterIntervalIntegral

/-! ### Fubini Equivalence and Simplex Volume -/

section Fubini

/-- Every function continuous on `closedOrderedSimplex k t` is Lebesgue integrable on
`orderedSimplex k t`. -/
theorem integrableOn_orderedSimplex_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} {t : ℝ} {f : (Fin k → ℝ) → E}
    (hf : ContinuousOn f (closedOrderedSimplex k t)) :
    IntegrableOn f (orderedSimplex k t) :=
  (hf.integrableOn_compact (isCompact_closedOrderedSimplex k t)).mono_set
    (orderedSimplex_subset_closedOrderedSimplex k t)

private lemma f_slice_ae_and_prod_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {t : ℝ} {f : (Fin (k + 1) → ℝ) → E}
    (hf : IntegrableOn f (orderedSimplex (k + 1) t))
    (ih : ∀ {u : ℝ}, 0 ≤ u → ∀ {g : (Fin k → ℝ) → E},
      IntegrableOn g (orderedSimplex k u) →
        ∫ x in orderedSimplex k u, g x = iterIntervalIntegral k u g) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
    let F : ℝ × (Fin k → ℝ) → E :=
      fun p ↦ (orderedSimplex (k + 1) t).indicator f (e.symm p)
    Integrable F (volume.prod volume) ∧
      (fun u : ℝ ↦ ∫ x, F (u, x)) =ᵐ[volume]
        (Set.Ioo 0 t).indicator
          (fun u ↦ iterIntervalIntegral k u (fun x ↦ f (Fin.snoc x u))) ∧
      ∫ y in orderedSimplex (k + 1) t, f y = ∫ p, F p ∂(volume.prod volume) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm
  have he_symm : ∀ (u : ℝ) (x : Fin k → ℝ), e.symm (u, x) = Fin.snoc x u := fun u x ↦ by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    exact Fin.insertNth_last' u x
  let F : ℝ × (Fin k → ℝ) → E :=
    fun p ↦ (orderedSimplex (k + 1) t).indicator f (e.symm p)
  have hmeas_ind : Integrable ((orderedSimplex (k + 1) t).indicator f) volume :=
    hf.integrable_indicator (measurableSet_orderedSimplex (k + 1) t)
  have hF_int : Integrable F (volume.prod volume) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 hmeas_ind
  have hpull : ∫ y in orderedSimplex (k + 1) t, f y = ∫ p, F p ∂(volume.prod volume) := by
    rw [← integral_indicator (measurableSet_orderedSimplex (k + 1) t)]
    exact (hmp.integral_comp e.symm.measurableEmbedding _).symm
  have hslice_ae_int : ∀ᵐ u ∂(volume : Measure ℝ), Integrable (fun x ↦ F (u, x)) volume :=
    (integrable_prod_iff hF_int.aestronglyMeasurable).mp hF_int |>.1
  have hslice_eq : (fun u : ℝ ↦ ∫ x, F (u, x)) =ᵐ[volume]
      (Set.Ioo 0 t).indicator
        (fun u ↦ iterIntervalIntegral k u (fun x ↦ f (Fin.snoc x u))) := by
    filter_upwards [hslice_ae_int] with u hu_int
    by_cases hu : u ∈ Set.Ioo 0 t
    · have hslice_fun : (fun x : Fin k → ℝ ↦ F (u, x)) =
          (orderedSimplex k u).indicator (fun x ↦ f (Fin.snoc x u)) := by
        ext x
        dsimp only [F]
        rw [he_symm]
        by_cases hx : x ∈ orderedSimplex k u
        · rw [indicator_of_mem hx, indicator_of_mem (finSnoc_mem_orderedSimplex_iff.2 ⟨hu, hx⟩)]
        · have hnot : Fin.snoc x u ∉ orderedSimplex (k + 1) t :=
            fun hmem ↦ hx (finSnoc_mem_orderedSimplex_iff.1 hmem).2
          rw [indicator_of_notMem hx, indicator_of_notMem hnot]
      rw [hslice_fun] at hu_int ⊢
      have hx_int : IntegrableOn (fun x ↦ f (Fin.snoc x u)) (orderedSimplex k u) :=
        (integrable_indicator_iff (measurableSet_orderedSimplex k u)).1 hu_int
      rw [integral_indicator (measurableSet_orderedSimplex k u), indicator_of_mem hu]
      exact ih hu.1.le hx_int
    · have hzero : (fun x : Fin k → ℝ ↦ F (u, x)) = 0 := by
        ext x
        dsimp only [F]
        rw [he_symm]
        have hnot : Fin.snoc x u ∉ orderedSimplex (k + 1) t :=
          fun hmem ↦ hu (finSnoc_mem_orderedSimplex_iff.1 hmem).1
        exact indicator_of_notMem hnot f
      rw [hzero, Pi.zero_def, integral_zero, indicator_of_notMem hu]
  exact ⟨hF_int, hslice_eq, hpull⟩

/-- **Fubini equivalence for `orderedSimplex`**: for $t \ge 0$ and any $E$-valued function
integrable on `orderedSimplex k t`, the Lebesgue set integral over `orderedSimplex k t` equals
`iterIntervalIntegral k t f`. -/
theorem integral_orderedSimplex_eq_iterIntervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    ∀ {k : ℕ} {t : ℝ}, 0 ≤ t → ∀ {f : (Fin k → ℝ) → E},
      IntegrableOn f (orderedSimplex k t) →
      ∫ y in orderedSimplex k t, f y = iterIntervalIntegral k t f
  | 0, _, _, f, _ => by
    rw [orderedSimplex_zero, Measure.restrict_univ, iterIntervalIntegral_zero]
    have hconst : f = fun _ ↦ f Fin.elim0 := by
      funext y
      congr 1
      exact Subsingleton.elim y Fin.elim0
    rw [hconst, integral_const, measureReal_def, MeasureTheory.volume_pi, Measure.pi_empty_univ]
    simp
  | k + 1, t, ht, f, hf => by
    obtain ⟨hF_int, hslice_eq, hpull⟩ :=
      f_slice_ae_and_prod_aux hf fun hu _ hx ↦
        integral_orderedSimplex_eq_iterIntervalIntegral hu hx
    rw [hpull, MeasureTheory.integral_prod _ hF_int, integral_congr_ae hslice_eq,
      integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht, iterIntervalIntegral_succ]

/-- For $t \ge 0$ and $f$ integrable on `orderedSimplex (k + 1) t`, the outer integrand
$u \mapsto I_k(u, x \mapsto f(\mathrm{snoc}(x, u)))$ is interval-integrable on $[0, t]$. -/
theorem intervalIntegrable_iterIntervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {f : (Fin (k + 1) → ℝ) → E} (hf : IntegrableOn f (orderedSimplex (k + 1) t)) :
    IntervalIntegrable (fun u ↦ iterIntervalIntegral k u (fun x ↦ f (Fin.snoc x u)))
      volume 0 t := by
  obtain ⟨hF_int, hslice_eq, _⟩ :=
    f_slice_ae_and_prod_aux hf fun hu _ hx ↦
      integral_orderedSimplex_eq_iterIntervalIntegral hu hx
  have hind_int : IntegrableOn (fun u ↦ iterIntervalIntegral k u (fun x ↦ f (Fin.snoc x u)))
      (Set.Ioo 0 t) volume :=
    (integrable_indicator_iff measurableSet_Ioo).1 (hF_int.integral_prod_left.congr hslice_eq)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
    (hind_int.congr_set_ae Ioo_ae_eq_Ioc.symm)

/-- Additivity of `iterIntervalIntegral` for functions integrable on `orderedSimplex k t` when
$t \ge 0$. -/
theorem iterIntervalIntegral_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {k : ℕ} {t : ℝ} (ht : 0 ≤ t) {f g : (Fin k → ℝ) → E}
    (hf : IntegrableOn f (orderedSimplex k t)) (hg : IntegrableOn g (orderedSimplex k t)) :
    iterIntervalIntegral k t (fun y ↦ f y + g y) =
      iterIntervalIntegral k t f + iterIntervalIntegral k t g := by
  have hadd : IntegrableOn (fun y ↦ f y + g y) (orderedSimplex k t) := hf.add hg
  rw [← integral_orderedSimplex_eq_iterIntervalIntegral ht hadd,
    ← integral_orderedSimplex_eq_iterIntervalIntegral ht hf,
    ← integral_orderedSimplex_eq_iterIntervalIntegral ht hg]
  exact integral_add hf hg

/-- Negation linearity of `iterIntervalIntegral`. -/
theorem iterIntervalIntegral_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (t : ℝ) (f : (Fin k → ℝ) → E) :
    iterIntervalIntegral k t (fun y ↦ -f y) = -iterIntervalIntegral k t f := by
  simpa using iterIntervalIntegral_smul k t (-1 : ℝ) f

/-- Subtraction linearity of `iterIntervalIntegral` for functions integrable on
`orderedSimplex k t` when $t \ge 0$. -/
theorem iterIntervalIntegral_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {k : ℕ} {t : ℝ} (ht : 0 ≤ t) {f g : (Fin k → ℝ) → E}
    (hf : IntegrableOn f (orderedSimplex k t)) (hg : IntegrableOn g (orderedSimplex k t)) :
    iterIntervalIntegral k t (fun y ↦ f y - g y) =
      iterIntervalIntegral k t f - iterIntervalIntegral k t g := by
  have hneg : IntegrableOn (fun y ↦ -g y) (orderedSimplex k t) := hg.neg
  simpa only [sub_eq_add_neg, iterIntervalIntegral_neg] using iterIntervalIntegral_add ht hf hneg

/-- Real Lebesgue volume of the open ordered simplex: for $t \ge 0$,
`(volume (orderedSimplex k t)).toReal = t ^ k / k!`. -/
theorem orderedSimplex_volume {k : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (volume (orderedSimplex k t)).toReal = t ^ k / (k.factorial : ℝ) := by
  have hint : IntegrableOn (fun _ : Fin k → ℝ ↦ (1 : ℝ)) (orderedSimplex k t) :=
    integrableOn_orderedSimplex_of_continuousOn continuousOn_const
  have hvol : (volume (orderedSimplex k t)).toReal =
      ∫ _ in orderedSimplex k t, (1 : ℝ) := by
    simp [measureReal_def]
  rw [hvol, integral_orderedSimplex_eq_iterIntervalIntegral ht hint, iterIntervalIntegral_const,
    smul_eq_mul, mul_one]

/-- Exact `ℝ≥0∞`-valued Lebesgue volume of the open ordered simplex `orderedSimplex k t` for
$t \ge 0$. -/
theorem volume_orderedSimplex {k : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    volume (orderedSimplex k t) = ENNReal.ofReal (t ^ k / (k.factorial : ℝ)) := by
  have hfin : volume (orderedSimplex k t) ≠ ⊤ :=
    ((isCompact_closedOrderedSimplex k t).measure_lt_top.trans_le'
      (measure_mono (orderedSimplex_subset_closedOrderedSimplex k t))).ne
  rw [← ENNReal.ofReal_toReal hfin, orderedSimplex_volume ht]

/-- Exact `ℝ≥0∞`-valued Lebesgue volume of the closed ordered simplex `closedOrderedSimplex k t`
for $t \ge 0$. -/
theorem volume_closedOrderedSimplex {k : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    volume (closedOrderedSimplex k t) = ENNReal.ofReal (t ^ k / (k.factorial : ℝ)) := by
  rw [← measure_congr (orderedSimplex_ae_eq_closedOrderedSimplex k t), volume_orderedSimplex ht]

end Fubini

/-! ### Time-Reversal Invariance, Cauchy's Repeated Integral, and Simplex Splitting -/

section ReversalAndCauchy

private lemma measurePreserving_sub_left_real (t : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ t - x) volume volume := by
  have h1 : MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
    Measure.measurePreserving_neg volume
  have h2 : MeasurePreserving (fun x : ℝ ↦ t + x) volume volume :=
    ⟨measurable_const_add t, by
      ext s hs
      rw [Measure.map_apply (measurable_const_add t) hs, measure_preimage_add]⟩
  have heq : (fun x : ℝ ↦ t - x) = (fun x ↦ t + x) ∘ (fun x ↦ -x) := by
    funext x
    exact sub_eq_add_neg t x
  rw [heq]
  exact h2.comp h1

/-- Measurable involution on $\mathbb{R}^k$ reversing and reflecting coordinates via
$y \mapsto (i \mapsto t - y_{\mathrm{rev}(i)})$. -/
def orderedSimplexRevEquiv (k : ℕ) (t : ℝ) : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) where
  toFun y i := t - y i.rev
  invFun y i := t - y i.rev
  left_inv y := by
    funext i
    simp
  right_inv y := by
    funext i
    simp
  measurable_toFun :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i.rev)
  measurable_invFun :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i.rev)

/-- Pointwise evaluation formula for `ProbabilityTheory.orderedSimplexRevEquiv`. -/
@[simp, grind =]
theorem orderedSimplexRevEquiv_apply (k : ℕ) (t : ℝ) (y : Fin k → ℝ) (i : Fin k) :
    orderedSimplexRevEquiv k t y i = t - y i.rev := by rfl

/-- `orderedSimplexRevEquiv k t` is self-inverse. -/
@[simp]
theorem orderedSimplexRevEquiv_symm (k : ℕ) (t : ℝ) :
    (orderedSimplexRevEquiv k t).symm = orderedSimplexRevEquiv k t := by rfl

/-- Time-reversal `orderedSimplexRevEquiv k t` preserves $k$-dimensional Lebesgue measure. -/
theorem measurePreserving_orderedSimplexRevEquiv (k : ℕ) (t : ℝ) :
    MeasurePreserving (orderedSimplexRevEquiv k t) volume volume := by
  have hsub : MeasurePreserving (fun (y : Fin k → ℝ) (i : Fin k) ↦ t - y i) volume volume :=
    volume_preserving_pi fun _ ↦ measurePreserving_sub_left_real t
  have hperm := volume_measurePreserving_piCongrLeft (fun _ : Fin k ↦ ℝ) (Fin.revPerm (n := k))
  have hcomp : (orderedSimplexRevEquiv k t : (Fin k → ℝ) → (Fin k → ℝ)) =
      (fun y i ↦ t - y i) ∘ (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) Fin.revPerm) := by
    funext y i
    simp only [Function.comp_apply, orderedSimplexRevEquiv_apply]
    have happly : MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) Fin.revPerm y i =
        y (Fin.revPerm.symm i) := by
      have h := MeasurableEquiv.piCongrLeft_apply_apply (Fin.revPerm (n := k))
        (β := fun _ : Fin k ↦ ℝ) y (Fin.revPerm.symm i)
      simpa using h
    rw [happly, Fin.revPerm_symm]
    rfl
  rw [hcomp]
  exact hsub.comp hperm

/-- `orderedSimplex k t` is invariant under `orderedSimplexRevEquiv k t`. -/
@[simp]
theorem preimage_orderedSimplexRevEquiv (k : ℕ) (t : ℝ) :
    orderedSimplexRevEquiv k t ⁻¹' orderedSimplex k t = orderedSimplex k t := by
  ext y
  simp only [mem_preimage, mem_orderedSimplex_iff, orderedSimplexRevEquiv_apply, mem_Ioo]
  constructor
  · rintro ⟨hsm, hIoo⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hlt := hsm (Fin.rev_lt_rev.mpr hij)
      simp only [orderedSimplexRevEquiv_apply, Fin.rev_rev] at hlt
      linarith
    · have hrev := hIoo i.rev
      simp only [Fin.rev_rev] at hrev
      exact ⟨by linarith [hrev.2], by linarith [hrev.1]⟩
  · rintro ⟨hsm, hIoo⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hlt := hsm (Fin.rev_lt_rev.mpr hij)
      simp only [orderedSimplexRevEquiv_apply]
      linarith
    · have hrev := hIoo i.rev
      exact ⟨by linarith [hrev.2], by linarith [hrev.1]⟩

/-- **Time-reversal invariance on the ordered simplex**:
`∫ y in orderedSimplex k t, f (fun i ↦ t - y i.rev) = ∫ y in orderedSimplex k t, f y`. -/
theorem integral_orderedSimplex_rev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (t : ℝ) (f : (Fin k → ℝ) → E) :
    ∫ y in orderedSimplex k t, f (fun i ↦ t - y i.rev) = ∫ y in orderedSimplex k t, f y := by
  have hmp := measurePreserving_orderedSimplexRevEquiv k t
  have heq : (fun y : Fin k → ℝ ↦ f (fun i ↦ t - y i.rev)) =
      f ∘ orderedSimplexRevEquiv k t := by
    funext y
    rfl
  rw [heq]
  conv_lhs => rw [← preimage_orderedSimplexRevEquiv k t]
  exact hmp.setIntegral_preimage_emb (orderedSimplexRevEquiv k t).measurableEmbedding f
    (orderedSimplex k t)

/-- Time-reversal invariance for `iterIntervalIntegral` when $t \ge 0$ and $f$ is integrable on
`orderedSimplex k t`. -/
theorem iterIntervalIntegral_rev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {k : ℕ} {t : ℝ} (ht : 0 ≤ t) {f : (Fin k → ℝ) → E}
    (hf : IntegrableOn f (orderedSimplex k t)) :
    iterIntervalIntegral k t (fun y ↦ f (fun i ↦ t - y i.rev)) =
      iterIntervalIntegral k t f := by
  have hmp := measurePreserving_orderedSimplexRevEquiv k t
  have hf_rev : IntegrableOn (f ∘ orderedSimplexRevEquiv k t) (orderedSimplex k t) := by
    have hcomp := (hmp.integrableOn_comp_preimage
      (orderedSimplexRevEquiv k t).measurableEmbedding (s := orderedSimplex k t)).2 hf
    simpa only [preimage_orderedSimplexRevEquiv] using hcomp
  have hf_rev' : IntegrableOn (fun y ↦ f (fun i ↦ t - y i.rev)) (orderedSimplex k t) := hf_rev
  rw [← integral_orderedSimplex_eq_iterIntervalIntegral ht hf_rev',
    ← integral_orderedSimplex_eq_iterIntervalIntegral ht hf]
  exact integral_orderedSimplex_rev k t f

/-- **Cauchy's repeated integration formula**: for $t \ge 0$, $m \in \mathbb{N}$, and a function
$g : \mathbb{R} \to E$ continuous on $[0, t]$,
`iterIntervalIntegral (m + 1) t (fun y ↦ g (y 0)) = ∫ s in (0 : ℝ)..t, ((t - s)^m / m!) • g s`. -/
theorem iterIntervalIntegral_first_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : ℕ} {t : ℝ} (ht : 0 ≤ t) {g : ℝ → E}
    (hg : ContinuousOn g (Set.Icc 0 t)) :
    iterIntervalIntegral (m + 1) t (fun y ↦ g (y 0)) =
      ∫ s in (0 : ℝ)..t, ((t - s) ^ m / (m.factorial : ℝ)) • g s := by
  have hcont : ContinuousOn (fun y : Fin (m + 1) → ℝ ↦ g (y 0))
      (closedOrderedSimplex (m + 1) t) :=
    hg.comp (continuous_apply 0).continuousOn fun _ hy ↦
      (mem_closedOrderedSimplex_iff.1 hy).2 0
  have hint : IntegrableOn (fun y : Fin (m + 1) → ℝ ↦ g (y 0))
      (orderedSimplex (m + 1) t) :=
    integrableOn_orderedSimplex_of_continuousOn hcont
  have hcont_rev : ContinuousOn (fun y : Fin (m + 1) → ℝ ↦ g (t - y (Fin.last m)))
      (closedOrderedSimplex (m + 1) t) := by
    refine hg.comp (continuous_const.sub (continuous_apply (Fin.last m))).continuousOn ?_
    intro y hy
    have hmem := (mem_closedOrderedSimplex_iff.1 hy).2 (Fin.last m)
    exact ⟨sub_nonneg.2 hmem.2, sub_le_self t hmem.1⟩
  have hint_rev : IntegrableOn (fun y : Fin (m + 1) → ℝ ↦ g (t - y (Fin.last m)))
      (orderedSimplex (m + 1) t) :=
    integrableOn_orderedSimplex_of_continuousOn hcont_rev
  have hrev0 : (0 : Fin (m + 1)).rev = Fin.last m := by
    ext
    simp [Fin.rev]
  calc iterIntervalIntegral (m + 1) t (fun y ↦ g (y 0))
      = ∫ y in orderedSimplex (m + 1) t, g (y 0) :=
        (integral_orderedSimplex_eq_iterIntervalIntegral ht hint).symm
    _ = ∫ y in orderedSimplex (m + 1) t, g (t - y (Fin.last m)) := by
        simpa only [hrev0] using (integral_orderedSimplex_rev (m + 1) t (fun y ↦ g (y 0))).symm
    _ = iterIntervalIntegral (m + 1) t (fun y ↦ g (t - y (Fin.last m))) :=
        integral_orderedSimplex_eq_iterIntervalIntegral ht hint_rev
    _ = ∫ u in (0 : ℝ)..t, (u ^ m / (m.factorial : ℝ)) • g (t - u) :=
        iterIntervalIntegral_last_coord m t (fun u ↦ g (t - u))
    _ = ∫ s in (0 : ℝ)..t, ((t - s) ^ m / (m.factorial : ℝ)) • g s := by
        have hch := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
          (fun s : ℝ ↦ ((t - s) ^ m / (m.factorial : ℝ)) • g s) t
        simp only [sub_self, sub_zero] at hch
        rw [← hch]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        simp only [sub_sub_cancel]

/-- Real-valued specialization of **Cauchy's repeated integration formula**. -/
theorem iterIntervalIntegral_first_coord_real {m : ℕ} {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 t)) :
    iterIntervalIntegral (m + 1) t (fun y ↦ g (y 0)) =
      ∫ s in (0 : ℝ)..t, g s * ((t - s) ^ m / (m.factorial : ℝ)) := by
  simpa only [smul_eq_mul, mul_comm] using iterIntervalIntegral_first_coord ht hg

end ReversalAndCauchy

/-! ### Translation Invariance and Simplex Splitting -/

section Splitting

private lemma measurePreserving_add_left_real (a : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ a + x) volume volume :=
  ⟨measurable_const_add a, by
    ext s hs
    rw [Measure.map_apply (measurable_const_add a) hs, measure_preimage_add]⟩

private def shiftEquiv (k : ℕ) (a : ℝ) : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) where
  toFun y i := a + y i
  invFun y i := y i - a
  left_inv y := by funext i; ring
  right_inv y := by funext i; ring
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_const.add (measurable_pi_apply i)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).sub measurable_const

private lemma shiftEquiv_apply (k : ℕ) (a : ℝ) (y : Fin k → ℝ) (i : Fin k) :
    shiftEquiv k a y i = a + y i := rfl

private lemma measurePreserving_shiftEquiv (k : ℕ) (a : ℝ) :
    MeasurePreserving (shiftEquiv k a) volume volume :=
  volume_preserving_pi fun _ ↦ measurePreserving_add_left_real a

/-- Translation invariance of open ordered simplex integrals from $[a, b]$ to $[0, b - a]$. -/
theorem integral_strictMono_Ioo_eq_orderedSimplex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) (a b : ℝ) (f : (Fin k → ℝ) → E) :
    ∫ y in {y : Fin k → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo a b}, f y =
      ∫ y in orderedSimplex k (b - a), f (fun i ↦ a + y i) := by
  have hmp := measurePreserving_shiftEquiv k a
  have hpre : shiftEquiv k a ⁻¹' {y : Fin k → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo a b} =
      orderedSimplex k (b - a) := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_orderedSimplex_iff, shiftEquiv_apply, mem_Ioo]
    constructor
    · rintro ⟨hsm, hIoo⟩
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · have hlt := hsm hij
        simp only [shiftEquiv_apply] at hlt
        linarith
      · exact ⟨by linarith [(hIoo i).1], by linarith [(hIoo i).2]⟩
    · rintro ⟨hsm, hIoo⟩
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · have hlt := hsm hij
        simp only [shiftEquiv_apply]
        linarith
      · exact ⟨by linarith [(hIoo i).1], by linarith [(hIoo i).2]⟩
  symm
  rw [← hpre]
  exact hmp.setIntegral_preimage_emb (shiftEquiv k a).measurableEmbedding f _

private def splitJoin (k p : ℕ) (s : ℝ) (x : Fin p → ℝ) (z : Fin (k - p) → ℝ) :
    Fin k → ℝ :=
  fun i ↦ if h : i.1 < p then x ⟨i.1, h⟩ else s + z ⟨i.1 - p, by omega⟩

private lemma splitJoin_lt {k p : ℕ} {s : ℝ} {x : Fin p → ℝ} {z : Fin (k - p) → ℝ}
    {i : Fin k} (hi : i.1 < p) :
    splitJoin k p s x z i = x ⟨i.1, hi⟩ := by
  dsimp only [splitJoin]
  exact dite_eq_iff.2 (Or.inl ⟨hi, rfl⟩)

private lemma splitJoin_ge {k p : ℕ} {s : ℝ} {x : Fin p → ℝ} {z : Fin (k - p) → ℝ}
    {i : Fin k} (hi : p ≤ i.1) :
    splitJoin k p s x z i = s + z ⟨i.1 - p, by have := i.2; omega⟩ := by
  dsimp only [splitJoin]
  exact dite_eq_iff.2 (Or.inr ⟨not_lt.2 hi, rfl⟩)

private lemma splitJoin_cast {k p : ℕ} (hp : p ≤ k) {s : ℝ} {x : Fin p → ℝ}
    {z : Fin (k - p) → ℝ} (i : Fin p) :
    splitJoin k p s x z ⟨i.1, i.2.trans_le hp⟩ = x i :=
  splitJoin_lt (k := k) i.2

private lemma splitJoin_add {k p : ℕ} (hp : p ≤ k) {s : ℝ} {x : Fin p → ℝ}
    {z : Fin (k - p) → ℝ} (j : Fin (k - p)) :
    splitJoin k p s x z ⟨p + j.1, by have := j.2; omega⟩ = s + z j := by
  rw [splitJoin_ge (by simp)]
  congr 2
  ext
  exact Nat.add_sub_cancel_left p j.1

private def splitEquiv (k p : ℕ) (hp : p ≤ k) (s : ℝ) :
    (Fin p → ℝ) × (Fin (k - p) → ℝ) ≃ᵐ (Fin k → ℝ) where
  toFun q := splitJoin k p s q.1 q.2
  invFun y := (fun i ↦ y ⟨i.1, by omega⟩, fun j ↦ y ⟨p + j.1, by omega⟩ - s)
  left_inv q := by
    ext1
    · funext i
      dsimp only [splitJoin]
      simp [i.2]
    · funext j
      dsimp only [splitJoin]
      have hnot : ¬ (p + j.1 < p) := by omega
      have hsub : p + j.1 - p = j.1 := by omega
      simp [hnot, hsub]
  right_inv y := by
    funext i
    dsimp only [splitJoin]
    split_ifs with h
    · rfl
    · have hadd : p + (i.1 - p) = i.1 := by omega
      simp [hadd]
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    change Measurable fun q : (Fin p → ℝ) × (Fin (k - p) → ℝ) ↦ splitJoin k p s q.1 q.2 i
    dsimp only [splitJoin]
    split_ifs with h
    · exact (measurable_pi_apply (⟨i.1, h⟩ : Fin p)).comp measurable_fst
    · exact measurable_const.add
        ((measurable_pi_apply (⟨i.1 - p, by have := i.2; omega⟩ : Fin (k - p))).comp
          measurable_snd)
  measurable_invFun := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.mpr fun i : Fin p ↦ measurable_pi_apply (⟨i.1, by omega⟩ : Fin k)
    · exact measurable_pi_iff.mpr fun j : Fin (k - p) ↦
        (measurable_pi_apply (⟨p + j.1, by omega⟩ : Fin k)).sub measurable_const

private lemma measurePreserving_splitEquiv (k p : ℕ) (hp : p ≤ k) (s : ℝ) :
    MeasurePreserving (splitEquiv k p hp s) (volume.prod volume) volume := by
  let eSub := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k ↦ ℝ) (fun i : Fin k ↦ i.1 < p)
  have hSub :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : Fin k ↦ ℝ) (fun i : Fin k ↦ i.1 < p)
  let eqL : Fin p ≃ {i : Fin k // i.1 < p} :=
    { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, i.2⟩
      invFun := fun i ↦ ⟨i.1.1, i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eqR : Fin (k - p) ≃ {i : Fin k // ¬ (i.1 < p)} :=
    { toFun := fun j ↦ ⟨⟨p + j.1, by have := j.2; omega⟩, by simp only; omega⟩
      invFun := fun j ↦ ⟨j.1.1 - p, by have := j.2; have := j.1.2; omega⟩
      left_inv := fun j ↦ by ext; simp
      right_inv := fun j ↦ by ext; simp only; have := j.2; omega }
  have hL : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin k // i.1 < p} ↦ ℝ) eqL) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : {i : Fin k // i.1 < p} ↦ ℝ) eqL
  have hR : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin k // ¬ (i.1 < p)} ↦ ℝ) eqR) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : {i : Fin k // ¬ (i.1 < p)} ↦ ℝ) eqR
  have hShift : MeasurePreserving (Prod.map id (shiftEquiv (k - p) s))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure (Fin p → ℝ))).prod
      (measurePreserving_shiftEquiv (k - p) s)
  have hLR : MeasurePreserving
      (Prod.map
        (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin k // i.1 < p} ↦ ℝ) eqL)
        (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin k // ¬ (i.1 < p)} ↦ ℝ) eqR))
      (volume.prod volume) (volume.prod volume) :=
    hL.prod hR
  have hcomp : (splitEquiv k p hp s : (Fin p → ℝ) × (Fin (k - p) → ℝ) → (Fin k → ℝ)) =
      eSub.symm ∘
        Prod.map
          (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin k // i.1 < p} ↦ ℝ) eqL)
          (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin k // ¬ (i.1 < p)} ↦ ℝ) eqR) ∘
        Prod.map id (shiftEquiv (k - p) s) := by
    funext ⟨x, z⟩ i
    simp only [Function.comp_apply, Prod.map_apply, id_eq, eSub,
      MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    change splitJoin k p s x z i = _
    split_ifs with h
    · rw [splitJoin_lt h]
      have h1 := MeasurableEquiv.piCongrLeft_apply_apply eqL (β := fun _ ↦ ℝ) x ⟨i.1, h⟩
      have heq : eqL ⟨i.1, h⟩ = ⟨i, h⟩ := rfl
      rw [heq] at h1
      exact h1.symm
    · rw [splitJoin_ge (not_lt.1 h)]
      have h1 := MeasurableEquiv.piCongrLeft_apply_apply eqR (β := fun _ ↦ ℝ)
        (shiftEquiv (k - p) s z) ⟨i.1 - p, by have := i.2; omega⟩
      have heq : eqR ⟨i.1 - p, by have := i.2; omega⟩ = ⟨i, h⟩ := by
        ext
        simp only [eqR, Equiv.coe_fn_mk]
        omega
      rw [heq] at h1
      rw [h1]
      rfl
  rw [hcomp]
  exact hSub.symm.comp (hLR.comp hShift)

private def splitPiece (k : ℕ) (s t : ℝ) (p : ℕ) : Set (Fin k → ℝ) :=
  {y ∈ orderedSimplex k t | (∀ i : Fin k, i.1 < p → y i < s) ∧ (∀ i : Fin k, p ≤ i.1 → s < y i)}

private lemma measurableSet_splitPiece (k : ℕ) (s t : ℝ) (p : ℕ) :
    MeasurableSet (splitPiece k s t p) := by
  have heq : splitPiece k s t p = orderedSimplex k t ∩
      ((⋂ i : Fin k, ⋂ (_ : i.1 < p), {y : Fin k → ℝ | y i < s}) ∩
        (⋂ i : Fin k, ⋂ (_ : p ≤ i.1), {y : Fin k → ℝ | s < y i})) := by
    ext y
    simp only [splitPiece, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [heq]
  refine (measurableSet_orderedSimplex k t).inter (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply i) measurable_const
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt measurable_const (measurable_pi_apply i)

private lemma preimage_splitEquiv_splitPiece (k p : ℕ) (hp : p ≤ k) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    splitEquiv k p hp s ⁻¹' splitPiece k s t p =
      orderedSimplex p s ×ˢ orderedSimplex (k - p) (t - s) := by
  ext ⟨x, z⟩
  simp only [mem_preimage, splitPiece, mem_ofPred_eq, mem_orderedSimplex_iff, mem_prod, mem_Ioo]
  change (StrictMono (splitJoin k p s x z) ∧
      ∀ a : Fin k, 0 < splitJoin k p s x z a ∧ splitJoin k p s x z a < t) ∧
      ((∀ a : Fin k, a.1 < p → splitJoin k p s x z a < s) ∧
        (∀ a : Fin k, p ≤ a.1 → s < splitJoin k p s x z a)) ↔
      (StrictMono x ∧ ∀ i : Fin p, 0 < x i ∧ x i < s) ∧
        (StrictMono z ∧ ∀ j : Fin (k - p), 0 < z j ∧ z j < t - s)
  constructor
  · rintro ⟨⟨hsm, hIoo⟩, hlt, hgt⟩
    refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩⟩
    · have h := hsm (show (⟨i.1, i.2.trans_le hp⟩ : Fin k) < ⟨j.1, j.2.trans_le hp⟩ from hij)
      rwa [splitJoin_cast hp i, splitJoin_cast hp j] at h
    · have h1 := hIoo ⟨i.1, i.2.trans_le hp⟩
      have h2 := hlt ⟨i.1, i.2.trans_le hp⟩ i.2
      rw [splitJoin_cast hp i] at h1 h2
      exact ⟨h1.1, h2⟩
    · have hi := i.2
      have hj := j.2
      have hlt' : (⟨p + i.1, by omega⟩ : Fin k) < ⟨p + j.1, by omega⟩ :=
        Nat.add_lt_add_left hij p
      have h := hsm hlt'
      rw [splitJoin_add hp i, splitJoin_add hp j] at h
      linarith
    · have hj := j.2
      have h1 := hIoo ⟨p + j.1, by omega⟩
      have h2 := hgt ⟨p + j.1, by omega⟩ (by simp)
      rw [splitJoin_add hp j] at h1 h2
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨⟨hsmx, hIoox⟩, ⟨hsmz, hIooz⟩⟩
    refine ⟨⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩, ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩⟩
    · by_cases ha : a.1 < p <;> by_cases hb : b.1 < p
      · rw [splitJoin_lt ha, splitJoin_lt hb]
        exact hsmx hab
      · rw [splitJoin_lt ha, splitJoin_ge (not_lt.1 hb)]
        have hxa := (hIoox ⟨a.1, ha⟩).2
        have hzb := (hIooz ⟨b.1 - p, by have := b.2; omega⟩).1
        linarith
      · have : a.1 < b.1 := hab
        omega
      · rw [splitJoin_ge (not_lt.1 ha), splitJoin_ge (not_lt.1 hb)]
        have ha' := a.2
        have hb' := b.2
        have hlt' : (⟨a.1 - p, by omega⟩ : Fin (k - p)) < ⟨b.1 - p, by omega⟩ := by
          change a.1 - p < b.1 - p
          change a.1 < b.1 at hab
          omega
        linarith [hsmz hlt']
    · by_cases ha : a.1 < p
      · rw [splitJoin_lt ha]
        exact ⟨(hIoox ⟨a.1, ha⟩).1, (hIoox ⟨a.1, ha⟩).2.trans_le hst⟩
      · rw [splitJoin_ge (not_lt.1 ha)]
        have ha' := a.2
        have hza := hIooz ⟨a.1 - p, by omega⟩
        exact ⟨by linarith, by linarith⟩
    · rw [splitJoin_lt ha]
      exact (hIoox ⟨a.1, ha⟩).2
    · rw [splitJoin_ge ha]
      linarith [(hIooz ⟨a.1 - p, by have := a.2; omega⟩).1]

private lemma splitPiece_subset (k : ℕ) (s t : ℝ) (p : ℕ) :
    splitPiece k s t p ⊆ orderedSimplex k t :=
  fun _ hy ↦ hy.1

private lemma pairwiseDisjoint_splitPiece (k : ℕ) (s t : ℝ) :
    (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint (splitPiece k s t) := by
  intro p hp q hq hpq
  rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] at hp hq
  change Disjoint (splitPiece k s t p) (splitPiece k s t q)
  rw [Set.disjoint_left]
  intro y hyp hyq
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · have h1 := hyp.2.2 ⟨p, hlt.trans_le hq⟩ (by simp)
    have h2 := hyq.2.1 ⟨p, hlt.trans_le hq⟩ hlt
    linarith
  · have h1 := hyq.2.2 ⟨q, hlt.trans_le hp⟩ (by simp)
    have h2 := hyp.2.1 ⟨q, hlt.trans_le hp⟩ hlt
    linarith

private lemma orderedSimplex_ae_eq_biUnion_splitPiece (k : ℕ) (s t : ℝ) :
    orderedSimplex k t =ᵐ[volume] ⋃ p ∈ Finset.range (k + 1), splitPiece k s t p := by
  classical
  have hsub : (⋃ p ∈ Finset.range (k + 1), splitPiece k s t p) ⊆ orderedSimplex k t :=
    iUnion₂_subset fun p _ ↦ splitPiece_subset k s t p
  have hzeroR : volume ((⋃ p ∈ Finset.range (k + 1), splitPiece k s t p) \ orderedSimplex k t) =
      0 := by
    rw [sdiff_eq_empty.2 hsub, measure_empty]
  have hdiff : orderedSimplex k t \ (⋃ p ∈ Finset.range (k + 1), splitPiece k s t p) ⊆
      ⋃ i : Fin k, {y : Fin k → ℝ | y i = s} := by
    intro y ⟨hy, hnot⟩
    by_contra hne
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hne
    let p : ℕ := (Finset.univ.filter fun i : Fin k ↦ y i < s).card
    have hp_le : p ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have hp_mem : p ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hp_le)
    have hy_split : y ∈ splitPiece k s t p := by
      refine ⟨hy, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · by_contra hle
        rw [not_lt] at hle
        have hsub_flt : Finset.univ.filter (fun j : Fin k ↦ y j < s) ⊆ Finset.Iio i := by
          intro j hj
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_Iio]
          exact (mem_orderedSimplex_iff.1 hy).1.lt_iff_lt.1 (lt_of_lt_of_le hj.2 hle)
        have hcard : p ≤ (Finset.Iio i).card := Finset.card_le_card hsub_flt
        rw [Fin.card_Iio] at hcard
        omega
      · by_contra hle
        rw [not_lt] at hle
        have hlt : y i < s := lt_of_le_of_ne hle (hne i)
        have hsub_flt : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin k ↦ y j < s) := by
          intro j hj
          rw [Finset.mem_Iic] at hj
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ j,
            ((mem_orderedSimplex_iff.1 hy).1.monotone hj).trans_lt hlt⟩
        have hcard : (Finset.Iic i).card ≤ p := Finset.card_le_card hsub_flt
        rw [Fin.card_Iic] at hcard
        omega
    exact hnot (mem_biUnion hp_mem hy_split)
  have hzeroL : volume (orderedSimplex k t \ ⋃ p ∈ Finset.range (k + 1), splitPiece k s t p) =
      0 :=
    measure_mono_null hdiff (measure_iUnion_null fun i ↦ volume_coord_eq_const i s)
  exact ae_eq_set.2 ⟨hzeroL, hzeroR⟩

/-- **Ordered-simplex splitting formula** for Lebesgue set integrals: for $0 \le s \le t$ and any
$f$ integrable on `orderedSimplex k t`, the integral decomposes over $0 \le p \le k$ into products
of `orderedSimplex p s` and `orderedSimplex (k - p) (t - s)`. -/
theorem integral_orderedSimplex_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {f : (Fin k → ℝ) → E}
    (hf : IntegrableOn f (orderedSimplex k t)) :
    ∫ y in orderedSimplex k t, f y =
      ∑ p ∈ Finset.range (k + 1),
        ∫ x in orderedSimplex p s, ∫ z in orderedSimplex (k - p) (t - s),
          f (fun i ↦
            if h : i.1 < p then x ⟨i.1, h⟩ else s + z ⟨i.1 - p, by have := i.2; omega⟩) := by
  rw [setIntegral_congr_set (orderedSimplex_ae_eq_biUnion_splitPiece k s t)]
  rw [integral_biUnion_finset (Finset.range (k + 1))
    (fun p _ ↦ measurableSet_splitPiece k s t p) (pairwiseDisjoint_splitPiece k s t)
    (fun p _ ↦ hf.mono_set (splitPiece_subset k s t p))]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_le : p ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
  have hmp := measurePreserving_splitEquiv k p hp_le s
  have hpiece : ∫ y in splitPiece k s t p, f y =
      ∫ q in orderedSimplex p s ×ˢ orderedSimplex (k - p) (t - s),
        f (splitEquiv k p hp_le s q) ∂(volume.prod volume) := by
    rw [← preimage_splitEquiv_splitPiece k p hp_le hs hst]
    exact (hmp.setIntegral_preimage_emb (splitEquiv k p hp_le s).measurableEmbedding f
      (splitPiece k s t p)).symm
  have hf_piece : IntegrableOn f (splitPiece k s t p) :=
    hf.mono_set (splitPiece_subset k s t p)
  have hf_prod : IntegrableOn (fun q ↦ f (splitEquiv k p hp_le s q))
      (orderedSimplex p s ×ˢ orderedSimplex (k - p) (t - s)) (volume.prod volume) := by
    rw [← preimage_splitEquiv_splitPiece k p hp_le hs hst]
    exact (hmp.integrableOn_comp_preimage (splitEquiv k p hp_le s).measurableEmbedding).2 hf_piece
  rw [hpiece, setIntegral_prod _ hf_prod]
  rfl

/-- **Ordered-simplex splitting formula** for `iterIntervalIntegral`: for $0 \le s \le t$ and any
$f$ integrable on `orderedSimplex k t`,
`iterIntervalIntegral k t f` decomposes over $0 \le p \le k$ into nested integrals on
`orderedSimplex p s` and `orderedSimplex (k - p) (t - s)`. -/
theorem iterIntervalIntegral_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {k : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {f : (Fin k → ℝ) → E}
    (hf : IntegrableOn f (orderedSimplex k t)) :
    iterIntervalIntegral k t f =
      ∑ p ∈ Finset.range (k + 1),
        iterIntervalIntegral p s fun x ↦
          iterIntervalIntegral (k - p) (t - s) fun z ↦
            f (fun i ↦
              if h : i.1 < p then x ⟨i.1, h⟩ else s + z ⟨i.1 - p, by have := i.2; omega⟩) := by
  have ht : 0 ≤ t := hs.trans hst
  have hts : 0 ≤ t - s := sub_nonneg.2 hst
  rw [← integral_orderedSimplex_eq_iterIntervalIntegral ht hf,
    integral_orderedSimplex_split hs hst hf]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_le : p ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
  have hmp := measurePreserving_splitEquiv k p hp_le s
  have hf_piece : IntegrableOn f (splitPiece k s t p) :=
    hf.mono_set (splitPiece_subset k s t p)
  have hf_prod : IntegrableOn (fun q ↦ f (splitEquiv k p hp_le s q))
      (orderedSimplex p s ×ˢ orderedSimplex (k - p) (t - s)) (volume.prod volume) := by
    rw [← preimage_splitEquiv_splitPiece k p hp_le hs hst]
    exact (hmp.integrableOn_comp_preimage (splitEquiv k p hp_le s).measurableEmbedding).2 hf_piece
  have hf_prod' : Integrable (fun q ↦ f (splitEquiv k p hp_le s q))
      ((volume.restrict (orderedSimplex p s)).prod
        (volume.restrict (orderedSimplex (k - p) (t - s)))) := by
    rw [Measure.prod_restrict]
    exact hf_prod
  have hinner_ae : ∀ᵐ x ∂(volume.restrict (orderedSimplex p s)),
      IntegrableOn (fun z ↦ f (splitEquiv k p hp_le s (x, z)))
        (orderedSimplex (k - p) (t - s)) :=
    (integrable_prod_iff hf_prod'.aestronglyMeasurable).1 hf_prod' |>.1
  have houter_int : IntegrableOn
      (fun x ↦ ∫ z in orderedSimplex (k - p) (t - s), f (splitEquiv k p hp_le s (x, z)))
      (orderedSimplex p s) :=
    hf_prod'.integral_prod_left
  have hcongr_ae :
      (fun x ↦ ∫ z in orderedSimplex (k - p) (t - s), f (splitEquiv k p hp_le s (x, z)))
        =ᵐ[volume.restrict (orderedSimplex p s)]
      (fun x ↦ iterIntervalIntegral (k - p) (t - s) fun z ↦
        f (splitEquiv k p hp_le s (x, z))) := by
    filter_upwards [hinner_ae] with x hx
    exact integral_orderedSimplex_eq_iterIntervalIntegral hts hx
  have houter_int' : IntegrableOn
      (fun x ↦ iterIntervalIntegral (k - p) (t - s) fun z ↦
        f (splitEquiv k p hp_le s (x, z)))
      (orderedSimplex p s) :=
    houter_int.congr_fun_ae hcongr_ae
  have hcongr_set : ∀ᵐ x ∂volume, x ∈ orderedSimplex p s →
      ∫ z in orderedSimplex (k - p) (t - s), f (splitEquiv k p hp_le s (x, z)) =
        iterIntervalIntegral (k - p) (t - s) fun z ↦
          f (splitEquiv k p hp_le s (x, z)) := by
    filter_upwards [(ae_restrict_iff' (measurableSet_orderedSimplex p s)).1 hinner_ae] with
      x hx hxmem
    exact integral_orderedSimplex_eq_iterIntervalIntegral hts (hx hxmem)
  change (∫ x in orderedSimplex p s,
      ∫ z in orderedSimplex (k - p) (t - s), f (splitEquiv k p hp_le s (x, z))) =
    iterIntervalIntegral p s fun x ↦
      iterIntervalIntegral (k - p) (t - s) fun z ↦ f (splitEquiv k p hp_le s (x, z))
  rw [setIntegral_congr_ae (measurableSet_orderedSimplex p s) hcongr_set]
  exact integral_orderedSimplex_eq_iterIntervalIntegral hs houter_int'

end Splitting

end ProbabilityTheory

