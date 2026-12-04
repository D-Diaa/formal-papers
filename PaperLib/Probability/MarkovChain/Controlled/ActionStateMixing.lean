module

public import PaperLib.Probability.MarkovChain.Controlled.Mixing

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Controlled Markov Chain Action–State Mixing Decomposition and Dobrushin Contraction

Total-variation mixing decomposition and Dobrushin contraction theory for discrete-time controlled
Markov chains on finite state and action spaces:

1. **Finite-window cylinder events**: `ProbabilityTheory.cmcWindowEvent` for contiguous trajectory
   blocks `[start, start + len - 1]`, with measurability and disjointness APIs.
2. **State and action mixing coefficients**: history-conditioned state mixing
   `ProbabilityTheory.cmcThetaHistoryMixing`, history-free Dobrushin state mixing
   `ProbabilityTheory.cmcThetaMixing`, and conditional action mixing
   `ProbabilityTheory.cmcGammaMixing`, together with `[0, 1]` bounds.
3. **Total-variation telescoping decomposition**:
   `ProbabilityTheory.cmcEtaBar_le_cmcThetaHistoryMixing_add_two_mul_sum` bounding weak-mixing
   coefficients by state mixing plus twice the cumulative action-mixing coefficients, and
   cumulative norm bounds `ProbabilityTheory.cmcDeltaNorm_le_of_sum_le`,
   `ProbabilityTheory.cmcDeltaNorm_le_of_tsum_le`, and
   `ProbabilityTheory.cmcDeltaNormOneIndexed_le_of_tsum_le`.
4. **Non-stationary Markov controls and Dobrushin contraction**:
   `ProbabilityTheory.IsMarkovControl`, `ProbabilityTheory.HasMarkovActions`, vanishing action
   mixing (`ProbabilityTheory.cmcGammaMixing_eq_zero_of_isMarkovControl`), geometric decay
   `ProbabilityTheory.cmcThetaHistoryMixing_le_pow_of_isMarkovControl` and
   `ProbabilityTheory.cmcThetaMixing_le_pow_of_isMarkovControl`, summability bounds,
   `ProbabilityTheory.hasBoundedEtaMixing_of_isMarkovControl`, and the concrete non-vacuity witness
   `ProbabilityTheory.exists_nontrivial_hasBoundedEtaMixing` on `Fin 2 × Fin 2`.

## Main declarations

* `ProbabilityTheory.cmcWindowEvent`, `ProbabilityTheory.measurableSet_cmcWindowEvent`
* `ProbabilityTheory.cmcThetaHistoryMixing`, `ProbabilityTheory.cmcThetaMixing`,
  `ProbabilityTheory.cmcGammaMixing`
* `ProbabilityTheory.cmcEtaBar_le_cmcThetaHistoryMixing_add_two_mul_sum`,
  `ProbabilityTheory.cmcDeltaNorm_le_of_sum_le`, `ProbabilityTheory.cmcDeltaNorm_le_of_tsum_le`,
  `ProbabilityTheory.cmcDeltaNormOneIndexed_le_of_tsum_le`,
  `ProbabilityTheory.hasBoundedEtaMixing_of_tsum_le`
* `ProbabilityTheory.IsMarkovControl`, `ProbabilityTheory.HasMarkovActions`,
  `ProbabilityTheory.hasMarkovActions_iff_exists_isMarkovControl`,
  `ProbabilityTheory.cmcGammaMixing_eq_zero_of_isMarkovControl`,
  `ProbabilityTheory.cmcThetaHistoryMixing_le_pow_of_isMarkovControl`,
  `ProbabilityTheory.cmcThetaMixing_le_pow_of_isMarkovControl`,
  `ProbabilityTheory.tsum_cmcThetaHistoryMixing_le_of_isMarkovControl`,
  `ProbabilityTheory.tsum_cmcThetaMixing_le_of_isMarkovControl`,
  `ProbabilityTheory.cmcDeltaNorm_le_of_isMarkovControl`,
  `ProbabilityTheory.hasBoundedEtaMixing_of_isMarkovControl`,
  `ProbabilityTheory.isMarkovControl_cmcPolicyTrajMeasure`,
  `ProbabilityTheory.exists_nontrivial_hasBoundedEtaMixing`
-/

@[expose] public section

open Filter Finset Function MeasureTheory MeasurableSpace Topology
open scoped ENNReal NNReal ProbabilityTheory BigOperators Matrix

namespace ProbabilityTheory

section DiscreteTVHelpers

private lemma half_sum_abs_nonneg {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    0 ≤ (1 / 2 : ℝ) * ∑ x : ι, |p x - q x| :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma half_sum_abs_le_one {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : ι, p x ≤ 1)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x : ι, q x ≤ 1) : (1 / 2 : ℝ) * ∑ x : ι, |p x - q x| ≤ 1 := by
  have hsum : ∑ x : ι, |p x - q x| ≤ ∑ x : ι, (p x + q x) := Finset.sum_le_sum fun x _ ↦
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hp0 x), abs_of_nonneg (hq0 x)])
  rw [Finset.sum_add_distrib] at hsum; linarith

private lemma abs_sum_sub_le_half_sum_abs {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (heq : ∑ x : ι, p x = ∑ x : ι, q x) (A : Finset ι) :
    |∑ x ∈ A, (p x - q x)| ≤ (1 / 2 : ℝ) * ∑ x : ι, |p x - q x| := by
  classical
  have hzero : ∑ x : ι, (p x - q x) = 0 := by rw [Finset.sum_sub_distrib, heq, sub_self]
  have h1 := Finset.abs_sum_le_sum_abs (fun x ↦ p x - q x) A
  have h2 := Finset.abs_sum_le_sum_abs (fun x ↦ p x - q x) Aᶜ
  rw [show ∑ x ∈ Aᶜ, (p x - q x) = - ∑ x ∈ A, (p x - q x) by
    linarith [Finset.sum_add_sum_compl A (fun x ↦ p x - q x)], abs_neg] at h2
  linarith [Finset.sum_add_sum_compl A (fun x ↦ |p x - q x|)]

private lemma half_sum_abs_prod_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q₁ q₂ : ι → ℝ} {α₁ α₂ α₀ : ι → κ → ℝ} {ε : ℝ}
    (hq₁0 : ∀ x, 0 ≤ q₁ x) (hq₂0 : ∀ x, 0 ≤ q₂ x)
    (hq₁1 : ∑ x : ι, q₁ x = 1) (hq₂1 : ∑ x : ι, q₂ x = 1)
    (hα₀0 : ∀ x y, 0 ≤ α₀ x y) (hα₀1 : ∀ x, ∑ y : κ, α₀ x y ≤ 1)
    (hε1 : ∀ x, 0 < q₁ x → (1 / 2 : ℝ) * ∑ y : κ, |α₁ x y - α₀ x y| ≤ ε)
    (hε2 : ∀ x, 0 < q₂ x → (1 / 2 : ℝ) * ∑ y : κ, |α₂ x y - α₀ x y| ≤ ε) :
    (1 / 2 : ℝ) * ∑ x : ι, ∑ y : κ, |q₁ x * α₁ x y - q₂ x * α₂ x y| ≤
      (1 / 2 : ℝ) * ∑ x : ι, |q₁ x - q₂ x| + 2 * ε := by
  have hpt : ∀ x : ι, ∑ y : κ, |q₁ x * α₁ x y - q₂ x * α₂ x y| ≤
      |q₁ x - q₂ x| + q₁ x * (∑ y : κ, |α₁ x y - α₀ x y|) +
        q₂ x * (∑ y : κ, |α₂ x y - α₀ x y|) := fun x ↦ by
    have hstep : ∀ y : κ, |q₁ x * α₁ x y - q₂ x * α₂ x y| ≤
        |q₁ x - q₂ x| * α₀ x y + q₁ x * |α₁ x y - α₀ x y| + q₂ x * |α₂ x y - α₀ x y| := fun y ↦ by
      have htri := abs_add_le ((q₁ x - q₂ x) * α₀ x y) (q₁ x * (α₁ x y - α₀ x y))
      rw [show q₁ x * α₁ x y - q₂ x * α₂ x y = (q₁ x - q₂ x) * α₀ x y +
        q₁ x * (α₁ x y - α₀ x y) + q₂ x * (α₀ x y - α₂ x y) by ring]
      have h12 : |(q₁ x - q₂ x) * α₀ x y + q₁ x * (α₁ x y - α₀ x y) +
            q₂ x * (α₀ x y - α₂ x y)| ≤ |(q₁ x - q₂ x) * α₀ x y| +
            |q₁ x * (α₁ x y - α₀ x y)| + |q₂ x * (α₀ x y - α₂ x y)| :=
        (abs_add_le _ _).trans (by linarith)
      rwa [abs_mul, abs_of_nonneg (hα₀0 x y), abs_mul, abs_of_nonneg (hq₁0 x),
        abs_mul, abs_of_nonneg (hq₂0 x), abs_sub_comm (α₀ x y)] at h12
    calc ∑ y : κ, |q₁ x * α₁ x y - q₂ x * α₂ x y|
        ≤ ∑ y : κ, (|q₁ x - q₂ x| * α₀ x y + q₁ x * |α₁ x y - α₀ x y| +
            q₂ x * |α₂ x y - α₀ x y|) := Finset.sum_le_sum fun y _ ↦ hstep y
      _ = |q₁ x - q₂ x| * (∑ y : κ, α₀ x y) + q₁ x * (∑ y : κ, |α₁ x y - α₀ x y|) +
            q₂ x * (∑ y : κ, |α₂ x y - α₀ x y|) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (hα₀1 x) (abs_nonneg (q₁ x - q₂ x))
          linarith
  have havg : ∀ (q : ι → ℝ) (α : ι → κ → ℝ), (∀ x, 0 ≤ q x) → ∑ x, q x = 1 →
      (∀ x, 0 < q x → (1 / 2 : ℝ) * ∑ y, |α x y - α₀ x y| ≤ ε) →
      (1 / 2 : ℝ) * ∑ x, q x * (∑ y, |α x y - α₀ x y|) ≤ ε := fun q α hq0 hq1 hε ↦ by
    have hle : ∑ x, q x * ((1 / 2 : ℝ) * ∑ y, |α x y - α₀ x y|) ≤ ε :=
      (Finset.sum_le_sum fun x _ ↦ (eq_or_lt_of_le (hq0 x)).elim (fun h0 ↦ by simp [← h0])
        (fun hp ↦ mul_le_mul_of_nonneg_left (hε x hp) (hq0 x))).trans_eq
        (by rw [← Finset.sum_mul, hq1, one_mul])
    simpa only [Finset.mul_sum, mul_left_comm (1 / 2 : ℝ)] using hle
  have htot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
  simp only [Finset.sum_add_distrib] at htot
  linarith [havg q₁ α₁ hq₁0 hq₁1 hε1, havg q₂ α₂ hq₂0 hq₂1 hε2]

private lemma half_sum_abs_le_one_sub_card_mul {S : Type*} [Fintype S] {p q : S → ℝ} {c : ℝ}
    (hp1 : ∑ t : S, p t = 1) (hq1 : ∑ t : S, q t = 1) (hpc : ∀ t, c ≤ p t) (hqc : ∀ t, c ≤ q t) :
    (1 / 2 : ℝ) * ∑ t : S, |p t - q t| ≤ 1 - (Fintype.card S : ℝ) * c := by
  have hsum : ∑ t : S, |p t - q t| ≤ ∑ t : S, ((p t - c) + (q t - c)) :=
    Finset.sum_le_sum fun t _ ↦ by
      rw [show p t - q t = (p t - c) - (q t - c) by ring]
      exact (abs_sub _ _).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.2 (hpc t)), abs_of_nonneg (sub_nonneg.2 (hqc t))])
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum; linarith

private lemma half_sum_abs_dobrushin_step {S : Type*} [Fintype S] {p q : S → ℝ} {K : S → S → ℝ}
    {c : ℝ} (hpq : ∑ s : S, p s = ∑ s : S, q s) (hK1 : ∀ s, ∑ t : S, K s t = 1)
    (hKc : ∀ s t, c ≤ K s t) :
    (1 / 2 : ℝ) * ∑ t : S, |(∑ s : S, p s * K s t) - (∑ s : S, q s * K s t)| ≤
      (1 - (Fintype.card S : ℝ) * c) * ((1 / 2 : ℝ) * ∑ s : S, |p s - q s|) := by
  have hzero : ∑ s : S, (p s - q s) = 0 := by rw [Finset.sum_sub_distrib, hpq, sub_self]
  have hpt : ∀ t : S, |(∑ s : S, p s * K s t) - (∑ s : S, q s * K s t)| ≤
      ∑ s : S, |p s - q s| * (K s t - c) := fun t ↦ by
    have hrew : (∑ s : S, p s * K s t) - (∑ s : S, q s * K s t) =
        ∑ s : S, (p s - q s) * (K s t - c) := by
      have hsub : ∑ s : S, (p s - q s) * (K s t - c) =
          (∑ s : S, (p s - q s) * K s t) - (∑ s : S, (p s - q s)) * c := by
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hsub, hzero, zero_mul, sub_zero, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hrew]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s _ ↦ by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hKc s t))])
  have htot : ∑ t : S, |(∑ s : S, p s * K s t) - (∑ s : S, q s * K s t)| ≤
      (1 - (Fintype.card S : ℝ) * c) * ∑ s : S, |p s - q s| :=
    calc ∑ t : S, |(∑ s : S, p s * K s t) - (∑ s : S, q s * K s t)|
        ≤ ∑ t : S, ∑ s : S, |p s - q s| * (K s t - c) := Finset.sum_le_sum fun t _ ↦ hpt t
      _ = ∑ s : S, ∑ t : S, |p s - q s| * (K s t - c) := Finset.sum_comm
      _ = ∑ s : S, |p s - q s| * (1 - (Fintype.card S : ℝ) * c) :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, hK1 s, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
      _ = (1 - (Fintype.card S : ℝ) * c) * ∑ s : S, |p s - q s| := by
          rw [← Finset.sum_mul, mul_comm]
  linarith

end DiscreteTVHelpers

section WindowEvents
variable {Ω S A : Type*}

/-- Contiguous finite-window cylinder event `{ω | ∀ r : Fin len, X (start + r) ω = (w r).1 ∧
a (start + r) ω = (w r).2}` over time steps `start, start + 1, ..., start + len - 1`. -/
def cmcWindowEvent (X : ℕ → Ω → S) (a : ℕ → Ω → A) (start len : ℕ)
    (w : Fin len → S × A) : Set Ω :=
  {ω | ∀ r : Fin len, X (start + r) ω = (w r).1 ∧ a (start + r) ω = (w r).2}

/-- Definitional formula for `cmcWindowEvent`. -/
lemma cmcWindowEvent_def (X : ℕ → Ω → S) (a : ℕ → Ω → A) (start len : ℕ) (w : Fin len → S × A) :
    cmcWindowEvent X a start len w =
      {ω | ∀ r : Fin len, X (start + r) ω = (w r).1 ∧ a (start + r) ω = (w r).2} := rfl

/-- Membership characterization for `cmcWindowEvent`. -/
@[grind =] lemma mem_cmcWindowEvent_iff (X : ℕ → Ω → S) (a : ℕ → Ω → A) (start len : ℕ)
    (w : Fin len → S × A) (ω : Ω) : ω ∈ cmcWindowEvent X a start len w ↔
      ∀ r : Fin len, X (start + r) ω = (w r).1 ∧ a (start + r) ω = (w r).2 := Iff.rfl

/-- An empty window (`len = 0`) imposes no constraint (`Set.univ`). -/
@[simp] lemma cmcWindowEvent_zero (X : ℕ → Ω → S) (a : ℕ → Ω → A) (start : ℕ)
    (w : Fin 0 → S × A) : cmcWindowEvent X a start 0 w = Set.univ := by
  ext ω; simp [mem_cmcWindowEvent_iff]

/-- Extending a window by one step via `Fin.snoc` intersects with the endpoint state-action
condition. -/
lemma cmcWindowEvent_snoc (X : ℕ → Ω → S) (a : ℕ → Ω → A) (start len : ℕ)
    (w : Fin len → S × A) (s : S) (l : A) :
    cmcWindowEvent X a start (len + 1) (Fin.snoc w (s, l)) =
      cmcWindowEvent X a start len w ∩ {ω | X (start + len) ω = s ∧ a (start + len) ω = l} := by
  ext ω
  simp only [mem_cmcWindowEvent_iff, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last, Set.mem_inter_iff, Set.mem_ofPred_eq]

/-- Distinct finite windows of the same start and length give disjoint cylinder events. -/
lemma cmcWindowEvent_disjoint (X : ℕ → Ω → S) (a : ℕ → Ω → A) (start len : ℕ) :
    Pairwise (Disjoint on cmcWindowEvent X a start len) := fun _ _ hne ↦ by
  dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro ω h1 h2
  exact hne (funext fun r ↦ Prod.ext ((h1 r).1.symm.trans (h2 r).1) ((h1 r).2.symm.trans (h2 r).2))

/-- Ambient measurability of `cmcWindowEvent`. -/
lemma measurableSet_cmcWindowEvent [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i))
    (start len : ℕ) (w : Fin len → S × A) : MeasurableSet (cmcWindowEvent X a start len w) := by
  rw [show cmcWindowEvent X a start len w =
      ⋂ r : Fin len, (X (start + r) ⁻¹' {(w r).1} ∩ a (start + r) ⁻¹' {(w r).2}) by
    ext ω; simp [cmcWindowEvent_def]]
  exact MeasurableSet.iInter fun r ↦
    ((hX _ (measurableSet_singleton _)).inter (ha _ (measurableSet_singleton _)))

/-- Filtration measurability of `cmcWindowEvent` at time `m` whenever `start + len ≤ m + 1`. -/
lemma Adapted.measurableSet_cmcWindowEvent {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ}
    (hX : Adapted ℱ X) (ha : Adapted ℱ a) {start len m : ℕ} (hlen : start + len ≤ m + 1)
    (w : Fin len → S × A) : MeasurableSet[ℱ m] (cmcWindowEvent X a start len w) := by
  rw [show cmcWindowEvent X a start len w =
      ⋂ r : Fin len, (X (start + r) ⁻¹' {(w r).1} ∩ a (start + r) ⁻¹' {(w r).2}) by
    ext ω; simp [cmcWindowEvent_def]]
  exact MeasurableSet.iInter fun r ↦
    ((hX.measurable_le (by omega) (measurableSet_singleton _)).inter
      (ha.measurable_le (by omega) (measurableSet_singleton _)))

end WindowEvents

section ActionStateMixingDefs

variable {Ω S A : Type*} [MeasurableSpace Ω]

private lemma sum_measureReal_inter_fiber_eq {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ι) (hf : Measurable f) (B : Set Ω) :
    ∑ x : ι, P.real ({ω | f ω = x} ∩ B) = P.real B := by
  have hm : ∀ x : ι, MeasurableSet ({ω | f ω = x} : Set Ω) := fun x ↦ hf (measurableSet_singleton x)
  have h_enn : ∑ x : ι, P ({ω | f ω = x} ∩ B) = P B := by
    calc ∑ x : ι, P ({ω | f ω = x} ∩ B)
        = ∑ x : ι, (P.restrict B) {ω | f ω = x} :=
            Finset.sum_congr rfl fun x _ ↦ (Measure.restrict_apply (hm x)).symm
      _ = (P.restrict B) (⋃ x ∈ (Finset.univ : Finset ι), {ω | f ω = x}) := by
            rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ by
              dsimp only [Function.onFun]; rw [Set.disjoint_left]
              intro _ h1 h2; exact hne (h1.symm.trans h2)) (fun x _ ↦ hm x)]
      _ = P B := by rw [show (⋃ x ∈ (Finset.univ : Finset ι), {ω | f ω = x}) = Set.univ by
            ext ω; simp, Measure.restrict_apply_univ]
  simp only [Measure.real]; rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _), h_enn]

private lemma sum_measureReal_inter_fiber_div_le_one {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ι) (hf : Measurable f) (B : Set Ω) :
    ∑ x : ι, P.real ({ω | f ω = x} ∩ B) / P.real B ≤ 1 := by
  rw [← Finset.sum_div, sum_measureReal_inter_fiber_eq P f hf B]
  by_cases hB : P.real B = 0 <;> simp [hB]

private lemma sum_measureReal_inter_fiber_div_eq_one {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ι) (hf : Measurable f) {B : Set Ω}
    (hB : 0 < P.real B) : ∑ x : ι, P.real ({ω | f ω = x} ∩ B) / P.real B = 1 := by
  rw [← Finset.sum_div, sum_measureReal_inter_fiber_eq P f hf B, div_self hB.ne']

private lemma half_sum_abs_fiber_div_le_one {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ι) (hf : Measurable f) (B₁ B₂ : Set Ω) :
    (1 / 2 : ℝ) * ∑ x : ι,
      |P.real ({ω | f ω = x} ∩ B₁) / P.real B₁ - P.real ({ω | f ω = x} ∩ B₂) / P.real B₂| ≤ 1 :=
  half_sum_abs_le_one (fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
    (sum_measureReal_inter_fiber_div_le_one P f hf B₁)
    (fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
    (sum_measureReal_inter_fiber_div_le_one P f hf B₂)

/-- History-conditioned state total-variation mixing coefficient `θ_{i,j}^{\mathrm{hist}}`:
supremum over histories `h : Fin i → S × A` and positive-probability state-action pairs
`(s₁, l₁)`, `(s₂, l₂)` at time `i` of the total variation distance between the conditional laws of
`X_j` given `(X_i = s₁, a_i = l₁, H_0^{i-1} = h)` and `(X_i = s₂, a_i = l₂, H_0^{i-1} = h)`. -/
noncomputable def cmcThetaHistoryMixing [Fintype S] (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (P : Measure Ω) (i j : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (h : Fin i → S × A) (s₁ s₂ : S) (l₁ l₂ : A),
    0 < P.real ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h) ∧
    0 < P.real ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h) ∧
    r = (1 / 2 : ℝ) * ∑ t : S,
      |P.real ({ω | X j ω = t} ∩
          ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h)) /
        P.real ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h) -
       P.real ({ω | X j ω = t} ∩
          ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h)) /
        P.real ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h)|}

/-- Definitional formula for `cmcThetaHistoryMixing`. -/
lemma cmcThetaHistoryMixing_def [Fintype S] (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω)
    (i j : ℕ) :
    cmcThetaHistoryMixing X a P i j =
      sSup {r : ℝ | ∃ (h : Fin i → S × A) (s₁ s₂ : S) (l₁ l₂ : A),
        0 < P.real ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h) ∧
        0 < P.real ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h) ∧
        r = (1 / 2 : ℝ) * ∑ t : S,
          |P.real ({ω | X j ω = t} ∩
              ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h)) /
            P.real ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h) -
           P.real ({ω | X j ω = t} ∩
              ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h)) /
            P.real ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h)|} :=
  rfl

/-- `cmcThetaHistoryMixing` is nonnegative. -/
lemma cmcThetaHistoryMixing_nonneg [Fintype S] (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω)
    (i j : ℕ) : 0 ≤ cmcThetaHistoryMixing X a P i j :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, hr⟩ ↦ hr ▸ half_sum_abs_nonneg _ _

/-- `cmcThetaHistoryMixing` is bounded above by `1`. -/
lemma cmcThetaHistoryMixing_le_one [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) [IsFiniteMeasure P] (i j : ℕ)
    (hXj : Measurable (X j)) : cmcThetaHistoryMixing X a P i j ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, _, _, _, _, _, _, hr⟩ ↦
    hr ▸ half_sum_abs_fiber_div_le_one P (X j) hXj _ _) zero_le_one

/-- Every positive-probability history-conditioned state TV distance is bounded above by
`cmcThetaHistoryMixing`. -/
lemma le_cmcThetaHistoryMixing [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) [IsFiniteMeasure P] (i j : ℕ)
    (hXj : Measurable (X j)) (h : Fin i → S × A) (s₁ s₂ : S) (l₁ l₂ : A)
    (h1 : 0 < P.real ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h))
    (h2 : 0 < P.real ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h)) :
    (1 / 2 : ℝ) * ∑ t : S,
      |P.real ({ω | X j ω = t} ∩
          ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h)) /
        P.real ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h) -
       P.real ({ω | X j ω = t} ∩
          ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h)) /
        P.real ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h)| ≤
      cmcThetaHistoryMixing X a P i j :=
  le_csSup ⟨1, fun _ ⟨_, _, _, _, _, _, _, hr⟩ ↦
    hr ▸ half_sum_abs_fiber_div_le_one P (X j) hXj _ _⟩ ⟨h, s₁, s₂, l₁, l₂, h1, h2, rfl⟩

/-- History-free Dobrushin state total-variation mixing coefficient `θ_{i,j}`: supremum over
positive-probability state-action pairs `(s₁, l₁)`, `(s₂, l₂)` at time `i` of the total variation
distance between `P(X_j = · | X_i = s₁, a_i = l₁)` and `P(X_j = · | X_i = s₂, a_i = l₂)`. -/
noncomputable def cmcThetaMixing [Fintype S] (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω)
    (i j : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (s₁ s₂ : S) (l₁ l₂ : A),
    0 < P.real {ω | X i ω = s₁ ∧ a i ω = l₁} ∧
    0 < P.real {ω | X i ω = s₂ ∧ a i ω = l₂} ∧
    r = (1 / 2 : ℝ) * ∑ t : S,
      |P.real ({ω | X j ω = t} ∩ {ω | X i ω = s₁ ∧ a i ω = l₁}) /
        P.real {ω | X i ω = s₁ ∧ a i ω = l₁} -
       P.real ({ω | X j ω = t} ∩ {ω | X i ω = s₂ ∧ a i ω = l₂}) /
        P.real {ω | X i ω = s₂ ∧ a i ω = l₂}|}

/-- Definitional formula for `cmcThetaMixing`. -/
lemma cmcThetaMixing_def [Fintype S] (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i j : ℕ) :
    cmcThetaMixing X a P i j =
      sSup {r : ℝ | ∃ (s₁ s₂ : S) (l₁ l₂ : A),
        0 < P.real {ω | X i ω = s₁ ∧ a i ω = l₁} ∧
        0 < P.real {ω | X i ω = s₂ ∧ a i ω = l₂} ∧
        r = (1 / 2 : ℝ) * ∑ t : S,
          |P.real ({ω | X j ω = t} ∩ {ω | X i ω = s₁ ∧ a i ω = l₁}) /
            P.real {ω | X i ω = s₁ ∧ a i ω = l₁} -
           P.real ({ω | X j ω = t} ∩ {ω | X i ω = s₂ ∧ a i ω = l₂}) /
            P.real {ω | X i ω = s₂ ∧ a i ω = l₂}|} :=
  rfl

/-- `cmcThetaMixing` is nonnegative. -/
lemma cmcThetaMixing_nonneg [Fintype S] (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω)
    (i j : ℕ) : 0 ≤ cmcThetaMixing X a P i j :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ hr ▸ half_sum_abs_nonneg _ _

/-- `cmcThetaMixing` is bounded above by `1`. -/
lemma cmcThetaMixing_le_one [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) [IsFiniteMeasure P] (i j : ℕ)
    (hXj : Measurable (X j)) : cmcThetaMixing X a P i j ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, _, _, _, _, _, hr⟩ ↦
    hr ▸ half_sum_abs_fiber_div_le_one P (X j) hXj _ _) zero_le_one

/-- Every positive-probability history-free state TV distance is bounded above by
`cmcThetaMixing`. -/
lemma le_cmcThetaMixing [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) [IsFiniteMeasure P] (i j : ℕ)
    (hXj : Measurable (X j)) (s₁ s₂ : S) (l₁ l₂ : A)
    (h1 : 0 < P.real {ω | X i ω = s₁ ∧ a i ω = l₁})
    (h2 : 0 < P.real {ω | X i ω = s₂ ∧ a i ω = l₂}) :
    (1 / 2 : ℝ) * ∑ t : S,
      |P.real ({ω | X j ω = t} ∩ {ω | X i ω = s₁ ∧ a i ω = l₁}) /
        P.real {ω | X i ω = s₁ ∧ a i ω = l₁} -
       P.real ({ω | X j ω = t} ∩ {ω | X i ω = s₂ ∧ a i ω = l₂}) /
        P.real {ω | X i ω = s₂ ∧ a i ω = l₂}| ≤
      cmcThetaMixing X a P i j :=
  le_csSup ⟨1, fun _ ⟨_, _, _, _, _, _, hr⟩ ↦
    hr ▸ half_sum_abs_fiber_div_le_one P (X j) hXj _ _⟩ ⟨s₁, s₂, l₁, l₂, h1, h2, rfl⟩

/-- Conditional action mixing coefficient `γ_{p,j,i}` measuring the supremum total variation
distance between `P(a_p = · | X_p = s_p, H_{i+j}^{p-1} = h_mid, H_0^i = h_past)` and
`P(a_p = · | X_p = s_p, H_{i+j}^{p-1} = h_mid)` over all positive-probability cylinders.

Note the argument order `(p j i : ℕ)` — target time `p`, lag `j`, past time `i` — in contrast
with `cmcThetaHistoryMixing X a P i j` (past time `i`, target time `j`). When `p ≤ i + j`
(in particular `p < i + j`), natural-number subtraction gives `p - (i + j) = 0`, so the
intermediate window `cmcWindowEvent X a (i + j) (p - (i + j)) h_mid` is empty (`Set.univ`). -/
noncomputable def cmcGammaMixing [Fintype A] (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω)
    (p j i : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (s_p : S) (h_mid : Fin (p - (i + j)) → S × A) (h_past : Fin (i + 1) → S × A),
    0 < P.real (cmcHistoryEvent X a i h_past ∩
      cmcWindowEvent X a (i + j) (p - (i + j)) h_mid ∩ {ω | X p ω = s_p}) ∧
    r = (1 / 2 : ℝ) * ∑ l : A,
      |P.real ({ω | a p ω = l} ∩ (cmcHistoryEvent X a i h_past ∩
          cmcWindowEvent X a (i + j) (p - (i + j)) h_mid ∩ {ω | X p ω = s_p})) /
        P.real (cmcHistoryEvent X a i h_past ∩
          cmcWindowEvent X a (i + j) (p - (i + j)) h_mid ∩ {ω | X p ω = s_p}) -
       P.real ({ω | a p ω = l} ∩
          (cmcWindowEvent X a (i + j) (p - (i + j)) h_mid ∩ {ω | X p ω = s_p})) /
        P.real (cmcWindowEvent X a (i + j) (p - (i + j)) h_mid ∩ {ω | X p ω = s_p})|}

/-- Definitional formula for `cmcGammaMixing`. -/
lemma cmcGammaMixing_def [Fintype A] (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω)
    (p j i : ℕ) :
    cmcGammaMixing X a P p j i =
      sSup {r : ℝ | ∃ (s_p : S) (h_mid : Fin (p - (i + j)) → S × A) (h_past : Fin (i + 1) → S × A),
        0 < P.real (cmcHistoryEvent X a i h_past ∩
          cmcWindowEvent X a (i + j) (p - (i + j)) h_mid ∩ {ω | X p ω = s_p}) ∧
        r = (1 / 2 : ℝ) * ∑ l : A,
          |P.real ({ω | a p ω = l} ∩ (cmcHistoryEvent X a i h_past ∩
              cmcWindowEvent X a (i + j) (p - (i + j)) h_mid ∩ {ω | X p ω = s_p})) /
            P.real (cmcHistoryEvent X a i h_past ∩
              cmcWindowEvent X a (i + j) (p - (i + j)) h_mid ∩ {ω | X p ω = s_p}) -
           P.real ({ω | a p ω = l} ∩
              (cmcWindowEvent X a (i + j) (p - (i + j)) h_mid ∩ {ω | X p ω = s_p})) /
            P.real (cmcWindowEvent X a (i + j) (p - (i + j)) h_mid ∩ {ω | X p ω = s_p})|} :=
  rfl

/-- `cmcGammaMixing` is nonnegative. -/
lemma cmcGammaMixing_nonneg [Fintype A] (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω)
    (p j i : ℕ) : 0 ≤ cmcGammaMixing X a P p j i :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ half_sum_abs_nonneg _ _

/-- `cmcGammaMixing` is bounded above by `1`. -/
lemma cmcGammaMixing_le_one [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) [IsFiniteMeasure P] (p j i : ℕ)
    (hap : Measurable (a p)) : cmcGammaMixing X a P p j i ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, _, _, _, hr⟩ ↦
    hr ▸ half_sum_abs_fiber_div_le_one P (a p) hap _ _) zero_le_one

/-- Every positive-probability conditional action TV distance is bounded above by
`cmcGammaMixing`. -/
lemma le_cmcGammaMixing [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) [IsFiniteMeasure P] (p j i : ℕ)
    (hap : Measurable (a p)) (s_p : S) (h_mid : Fin (p - (i + j)) → S × A)
    (h_past : Fin (i + 1) → S × A)
    (hpos : 0 < P.real (cmcHistoryEvent X a i h_past ∩
      cmcWindowEvent X a (i + j) (p - (i + j)) h_mid ∩ {ω | X p ω = s_p})) :
    (1 / 2 : ℝ) * ∑ l : A,
      |P.real ({ω | a p ω = l} ∩ (cmcHistoryEvent X a i h_past ∩
          cmcWindowEvent X a (i + j) (p - (i + j)) h_mid ∩ {ω | X p ω = s_p})) /
        P.real (cmcHistoryEvent X a i h_past ∩
          cmcWindowEvent X a (i + j) (p - (i + j)) h_mid ∩ {ω | X p ω = s_p}) -
       P.real ({ω | a p ω = l} ∩
          (cmcWindowEvent X a (i + j) (p - (i + j)) h_mid ∩ {ω | X p ω = s_p})) /
        P.real (cmcWindowEvent X a (i + j) (p - (i + j)) h_mid ∩ {ω | X p ω = s_p})| ≤
      cmcGammaMixing X a P p j i :=
  le_csSup ⟨1, fun _ ⟨_, _, _, _, hr⟩ ↦
    hr ▸ half_sum_abs_fiber_div_le_one P (a p) hap _ _⟩ ⟨s_p, h_mid, h_past, hpos, rfl⟩

end ActionStateMixingDefs

section TVTelescopingBound

private lemma cmcHistoryEvent_snoc_eq_inter {Ω S A : Type*}
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (i : ℕ) (h : Fin i → S × A) (s : S) (l : A) :
    cmcHistoryEvent X a i (Fin.snoc h (s, l)) =
      {ω | X i ω = s ∧ a i ω = l} ∩ cmcPreHistoryEvent X a i h := by
  ext ω
  simp only [mem_cmcHistoryEvent_iff, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Set.mem_inter_iff, Set.mem_ofPred_eq, mem_cmcPreHistoryEvent_iff, Prod.ext_iff]
  tauto

private lemma cmcWindowEvent_eq_univ_of_eq_zero {Ω S A : Type*}
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (start : ℕ) {len : ℕ} (hlen : len = 0)
    (w : Fin len → S × A) : cmcWindowEvent X a start len w = Set.univ := by
  subst hlen; exact cmcWindowEvent_zero X a start w

private lemma measureReal_inter_div_mul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (A B C : Set Ω) (hBC : B ⊆ C) :
    P.real (A ∩ B) / P.real C = (P.real B / P.real C) * (P.real (A ∩ B) / P.real B) := by
  by_cases hB : P.real B = 0
  · have hAB : P.real (A ∩ B) = 0 := le_antisymm
      ((measureReal_mono Set.inter_subset_right).trans_eq hB) measureReal_nonneg
    simp [hB, hAB]
  · have hC : P.real C ≠ 0 := fun h0 ↦
      hB (le_antisymm ((measureReal_mono hBC).trans_eq h0) measureReal_nonneg)
    field_simp [hB, hC]

private lemma sum_measureReal_cmcWindowEvent_inter {Ω S A : Type*} [MeasurableSpace Ω]
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i))
    (P : Measure Ω) [IsFiniteMeasure P] (start len : ℕ) (B : Set Ω) :
    ∑ w : Fin len → S × A, P.real (cmcWindowEvent X a start len w ∩ B) = P.real B := by
  let f : Ω → (Fin len → S × A) := fun ω r ↦ (X (start + r) ω, a (start + r) ω)
  have hf : Measurable f := Measurable.of_eval fun r ↦ (hX _).prodMk (ha _)
  have heq : ∀ w, cmcWindowEvent X a start len w = {ω | f ω = w} := fun w ↦ by
    ext ω; simp [mem_cmcWindowEvent_iff, f, funext_iff, Prod.ext_iff]
  simp_rw [heq]; exact sum_measureReal_inter_fiber_eq P f hf B

private lemma cmc_measureReal_inter_next_state_of_adapted {Ω S A : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ} {M : A → S → S → ℝ} {P : Measure Ω}
    (hcmc : IsControlledMarkovChain X a ℱ M P) [IsProbabilityMeasure P]
    (m : ℕ) {E : Set Ω} (hE : MeasurableSet[ℱ m] E)
    {s₀ : S} {l₀ : A} (hEn : ∀ ω ∈ E, X m ω = s₀ ∧ a m ω = l₀) (t : S) :
    P.real (E ∩ {ω | X (m + 1) ω = t}) = M l₀ s₀ t * P.real E := by
  classical
  have hEm : MeasurableSet E := ℱ.le m _ hE
  have hXt : MeasurableSet {ω | X (m + 1) ω = t} :=
    hcmc.measurable_state (m + 1) (measurableSet_singleton t)
  have hf_int : Integrable ({ω | X (m + 1) ω = t}.indicator (fun _ ↦ (1 : ℝ))) P :=
    Integrable.of_bound (measurable_const.indicator hXt).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num)
  calc P.real (E ∩ {ω | X (m + 1) ω = t})
      = ∫ ω in E ∩ {ω | X (m + 1) ω = t}, (1 : ℝ) ∂P := by rw [setIntegral_one_eq_measureReal]
    _ = ∫ ω in E, ({ω | X (m + 1) ω = t}.indicator (fun _ ↦ (1 : ℝ))) ω ∂P :=
        (setIntegral_indicator hXt).symm
    _ = ∫ ω in E, P[{ω | X (m + 1) ω = t}.indicator (fun _ ↦ (1 : ℝ)) | ℱ m] ω ∂P :=
        (setIntegral_condExp (ℱ.le m) hf_int hE).symm
    _ = ∫ ω in E, M (a m ω) (X m ω) t ∂P :=
        setIntegral_congr_ae hEm ((hcmc.condExp_next m t).mono fun ω hω _ ↦ hω)
    _ = ∫ _ω in E, M l₀ s₀ t ∂P :=
        setIntegral_congr_fun hEm fun ω hω ↦ by rw [(hEn ω hω).1, (hEn ω hω).2]
    _ = M l₀ s₀ t * P.real E := by rw [setIntegral_const, smul_eq_mul, mul_comm]

private def finSnocEquiv {α : Type*} (k : ℕ) : (Fin (k + 2) → α) ≃ (Fin (k + 1) → α) × α where
  toFun w := (Fin.init w, w (Fin.last (k + 1)))
  invFun p := Fin.snoc p.1 p.2
  left_inv w := Fin.snoc_init_self w
  right_inv p := Prod.ext (by simp) (by simp)

private lemma measureReal_biUnion_inter_eq_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (s : Finset ι) (f : ι → Set Ω) (H : Set Ω)
    (hm : ∀ x ∈ s, MeasurableSet (f x)) (hd : Set.Pairwise (s : Set ι) (Disjoint on f)) :
    P.real ((⋃ x ∈ s, f x) ∩ H) = ∑ x ∈ s, P.real (f x ∩ H) := by
  have h_enn : P ((⋃ x ∈ s, f x) ∩ H) = ∑ x ∈ s, P (f x ∩ H) := by
    calc P ((⋃ x ∈ s, f x) ∩ H)
        = (P.restrict H) (⋃ x ∈ s, f x) :=
            (Measure.restrict_apply (Finset.measurableSet_biUnion s hm)).symm
      _ = ∑ x ∈ s, (P.restrict H) (f x) := measure_biUnion_finset hd hm
      _ = ∑ x ∈ s, P (f x ∩ H) := Finset.sum_congr rfl fun x hx ↦ Measure.restrict_apply (hm x hx)
  simp only [Measure.real]
  rw [h_enn, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)]

private lemma sum_Ico_le_tsum_shift {f : ℕ → ℝ} (a b : ℕ) (hf : ∀ k, 0 ≤ f (a + k))
    (hsum : Summable fun k : ℕ ↦ f (a + k)) : ∑ j ∈ Finset.Ico a b, f j ≤ ∑' k : ℕ, f (a + k) := by
  rw [Finset.sum_Ico_eq_sum_range]
  exact hsum.sum_le_tsum _ fun _ _ ↦ hf _

private lemma sum_Ico_theta_le_tsum {Ω S A : Type*} [MeasurableSpace Ω] [Fintype S]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i n : ℕ)
    (hsum : Summable (fun k : ℕ ↦ cmcThetaHistoryMixing X a P i (i + k + 1))) :
    ∑ j ∈ Finset.Ico (i + 1) n, cmcThetaHistoryMixing X a P i j ≤
      ∑' k : ℕ, cmcThetaHistoryMixing X a P i (i + k + 1) := by
  have h := sum_Ico_le_tsum_shift (f := cmcThetaHistoryMixing X a P i) (i + 1) n
    (fun _ ↦ cmcThetaHistoryMixing_nonneg X a P i _)
    (by simpa only [add_right_comm] using hsum)
  simpa only [add_right_comm] using h

private lemma sum_Ico_Icc_gamma_le_tsum {Ω S A : Type*} [MeasurableSpace Ω] [Fintype A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (i m n : ℕ)
    (hinner : ∀ k : ℕ, Summable (fun r : ℕ ↦ cmcGammaMixing X a P (i + k + 1 + r) (k + 1) i))
    (houter : Summable (fun k : ℕ ↦ ∑' r : ℕ, cmcGammaMixing X a P (i + k + 1 + r) (k + 1) i)) :
    ∑ j ∈ Finset.Ico (i + 1) n, ∑ p ∈ Finset.Icc j m, cmcGammaMixing X a P p (j - i) i ≤
      ∑' k : ℕ, ∑' r : ℕ, cmcGammaMixing X a P (i + k + 1 + r) (k + 1) i := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h1 : ∀ k ∈ Finset.range (n - (i + 1)),
      ∑ p ∈ Finset.Icc (i + 1 + k) m, cmcGammaMixing X a P p (i + 1 + k - i) i ≤
        ∑' r : ℕ, cmcGammaMixing X a P (i + k + 1 + r) (k + 1) i := fun k _ ↦ by
    have hIcc : Finset.Icc (i + 1 + k) m = Finset.Ico (i + 1 + k) (m + 1) := by
      ext p; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, show i + 1 + k - i = k + 1 by omega]
    have h := sum_Ico_le_tsum_shift (f := fun p ↦ cmcGammaMixing X a P p (k + 1) i)
      (i + 1 + k) (m + 1) (fun _ ↦ cmcGammaMixing_nonneg X a P _ _ i)
      (by simpa only [show ∀ r, i + 1 + k + r = i + k + 1 + r by omega] using hinner k)
    simpa only [show ∀ r, i + 1 + k + r = i + k + 1 + r by omega] using h
  exact (Finset.sum_le_sum h1).trans
    (houter.sum_le_tsum _ fun _ _ ↦ tsum_nonneg fun _ ↦ cmcGammaMixing_nonneg X a P _ _ i)

section
variable {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ} {M : A → S → S → ℝ} {P : Measure Ω}

private lemma cmc_tv_window_le (hcmc : IsControlledMarkovChain X a ℱ M P) [IsProbabilityMeasure P]
    {i j : ℕ} (hij : i < j) (h : Fin i → S × A) (s₁ s₂ : S) (l₁ l₂ : A)
    (h1 : 0 < P.real ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h))
    (h2 : 0 < P.real ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h)) (k : ℕ) :
    (1 / 2 : ℝ) * ∑ w : Fin (k + 1) → S × A,
      |P.real (cmcWindowEvent X a j (k + 1) w ∩
          ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h)) /
        P.real ({ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h) -
       P.real (cmcWindowEvent X a j (k + 1) w ∩
          ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h)) /
        P.real ({ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h)| ≤
      cmcThetaHistoryMixing X a P i j +
        2 * ∑ p ∈ Finset.Icc j (j + k), cmcGammaMixing X a P p (j - i) i := by
  let H₁ := {ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h
  let H₂ := {ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h
  induction k with
  | zero =>
    rw [add_zero, Finset.Icc_self, Finset.sum_singleton]
    have hreidx : ∑ w : Fin 1 → S × A,
          |P.real (cmcWindowEvent X a j 1 w ∩ H₁) / P.real H₁ -
           P.real (cmcWindowEvent X a j 1 w ∩ H₂) / P.real H₂| =
        ∑ s : S, ∑ l : A,
          |P.real ({ω | a j ω = l} ∩ ({ω | X j ω = s} ∩ H₁)) / P.real H₁ -
           P.real ({ω | a j ω = l} ∩ ({ω | X j ω = s} ∩ H₂)) / P.real H₂| := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (S × A)) _ _ fun w ↦ ?_
      have hwin : cmcWindowEvent X a j 1 w = {ω | a j ω = (w 0).2} ∩ {ω | X j ω = (w 0).1} := by
        ext ω; simp only [mem_cmcWindowEvent_iff, Fin.forall_fin_one, Fin.val_zero, add_zero,
          Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [hwin, Set.inter_assoc, Set.inter_assoc]; rfl
    change (1 / 2 : ℝ) * ∑ w : Fin 1 → S × A,
        |P.real (cmcWindowEvent X a j 1 w ∩ H₁) / P.real H₁ -
         P.real (cmcWindowEvent X a j 1 w ∩ H₂) / P.real H₂| ≤ _
    rw [hreidx]
    let q₁ : S → ℝ := fun s ↦ P.real ({ω | X j ω = s} ∩ H₁) / P.real H₁
    let q₂ : S → ℝ := fun s ↦ P.real ({ω | X j ω = s} ∩ H₂) / P.real H₂
    let α₁ : S → A → ℝ := fun s l ↦
      P.real ({ω | a j ω = l} ∩ ({ω | X j ω = s} ∩ H₁)) / P.real ({ω | X j ω = s} ∩ H₁)
    let α₂ : S → A → ℝ := fun s l ↦
      P.real ({ω | a j ω = l} ∩ ({ω | X j ω = s} ∩ H₂)) / P.real ({ω | X j ω = s} ∩ H₂)
    let α₀ : S → A → ℝ := fun s l ↦
      P.real ({ω | a j ω = l} ∩ {ω | X j ω = s}) / P.real {ω | X j ω = s}
    have hprod : ∑ s : S, ∑ l : A,
          |P.real ({ω | a j ω = l} ∩ ({ω | X j ω = s} ∩ H₁)) / P.real H₁ -
           P.real ({ω | a j ω = l} ∩ ({ω | X j ω = s} ∩ H₂)) / P.real H₂| =
        ∑ s : S, ∑ l : A, |q₁ s * α₁ s l - q₂ s * α₂ s l| :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [measureReal_inter_div_mul P _ _ H₁ Set.inter_subset_right,
          measureReal_inter_div_mul P _ _ H₂ Set.inter_subset_right]
    rw [hprod]
    let h_mid0 : Fin (j - (i + (j - i))) → S × A := fun r ↦ absurd r.2 (by omega)
    have hwin0 := cmcWindowEvent_eq_univ_of_eq_zero X a (i + (j - i)) (by omega) h_mid0
    have hγ_bd : ∀ s₀ l₀ s, 0 < P.real ({ω | X j ω = s} ∩
          ({ω | X i ω = s₀ ∧ a i ω = l₀} ∩ cmcPreHistoryEvent X a i h)) →
        (1 / 2 : ℝ) * ∑ l : A,
          |P.real ({ω | a j ω = l} ∩ ({ω | X j ω = s} ∩
              ({ω | X i ω = s₀ ∧ a i ω = l₀} ∩ cmcPreHistoryEvent X a i h))) /
            P.real ({ω | X j ω = s} ∩
              ({ω | X i ω = s₀ ∧ a i ω = l₀} ∩ cmcPreHistoryEvent X a i h)) - α₀ s l| ≤
          cmcGammaMixing X a P j (j - i) i := fun s₀ l₀ s hpos ↦ by
      have hset : cmcHistoryEvent X a i (Fin.snoc h (s₀, l₀)) ∩
          cmcWindowEvent X a (i + (j - i)) (j - (i + (j - i))) h_mid0 ∩ {ω | X j ω = s} =
          {ω | X j ω = s} ∩ ({ω | X i ω = s₀ ∧ a i ω = l₀} ∩ cmcPreHistoryEvent X a i h) := by
        rw [hwin0, Set.inter_univ, Set.inter_comm, cmcHistoryEvent_snoc_eq_inter]
      have hle := le_cmcGammaMixing X a P j (j - i) i (hcmc.measurable_action j)
        s h_mid0 (Fin.snoc h (s₀, l₀)) (hset.symm ▸ hpos)
      rwa [hset, hwin0, Set.univ_inter] at hle
    have hstep := half_sum_abs_prod_sub_le (q₁ := q₁) (q₂ := q₂) (α₁ := α₁) (α₂ := α₂) (α₀ := α₀)
      (ε := cmcGammaMixing X a P j (j - i) i)
      (fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
      (fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
      (sum_measureReal_inter_fiber_div_eq_one P (X j) (hcmc.measurable_state j) h1)
      (sum_measureReal_inter_fiber_div_eq_one P (X j) (hcmc.measurable_state j) h2)
      (fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
      (fun _ ↦ sum_measureReal_inter_fiber_div_le_one P (a j) (hcmc.measurable_action j) _)
      (fun s hs ↦ hγ_bd s₁ l₁ s ((div_pos_iff_of_pos_right h1).1 hs))
      (fun s hs ↦ hγ_bd s₂ l₂ s ((div_pos_iff_of_pos_right h2).1 hs))
    linarith [le_cmcThetaHistoryMixing X a P i j (hcmc.measurable_state j) h s₁ s₂ l₁ l₂ h1 h2]
  | succ k ih =>
    have hIcc : Finset.Icc j (j + (k + 1)) = insert (j + k + 1) (Finset.Icc j (j + k)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp : j + k + 1 ∉ Finset.Icc j (j + k))]
    let B₁ : (Fin (k + 1) → S × A) → Set Ω := fun w ↦ cmcWindowEvent X a j (k + 1) w ∩ H₁
    let B₂ : (Fin (k + 1) → S × A) → Set Ω := fun w ↦ cmcWindowEvent X a j (k + 1) w ∩ H₂
    have hreidx : ∑ w' : Fin (k + 2) → S × A,
          |P.real (cmcWindowEvent X a j (k + 2) w' ∩ H₁) / P.real H₁ -
           P.real (cmcWindowEvent X a j (k + 2) w' ∩ H₂) / P.real H₂| =
        ∑ p : (Fin (k + 1) → S × A) × S, ∑ l : A,
          |P.real ({ω | a (j + k + 1) ω = l} ∩ (B₁ p.1 ∩ {ω | X (j + k + 1) ω = p.2})) /
              P.real H₁ -
           P.real ({ω | a (j + k + 1) ω = l} ∩ (B₂ p.1 ∩ {ω | X (j + k + 1) ω = p.2})) /
              P.real H₂| := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv ((finSnocEquiv k).trans (Equiv.prodAssoc _ S A).symm) _ _ fun w' ↦ ?_
      have hset : ∀ H : Set Ω, cmcWindowEvent X a j (k + 2) w' ∩ H =
          {ω | a (j + k + 1) ω = (w' (Fin.last (k + 1))).2} ∩
            ((cmcWindowEvent X a j (k + 1) (Fin.init w') ∩ H) ∩
              {ω | X (j + k + 1) ω = (w' (Fin.last (k + 1))).1}) := fun H ↦ by
        conv_lhs => rw [← Fin.snoc_init_self w']
        rw [show (w' (Fin.last (k + 1))) = ((w' (Fin.last (k + 1))).1, (w' (Fin.last (k + 1))).2)
            from rfl, cmcWindowEvent_snoc, show j + (k + 1) = j + k + 1 by omega]
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [hset H₁, hset H₂]; rfl
    change (1 / 2 : ℝ) * ∑ w' : Fin (k + 2) → S × A,
        |P.real (cmcWindowEvent X a j (k + 2) w' ∩ H₁) / P.real H₁ -
         P.real (cmcWindowEvent X a j (k + 2) w' ∩ H₂) / P.real H₂| ≤ _
    rw [hreidx]
    let q₁ : (Fin (k + 1) → S × A) × S → ℝ :=
      fun p ↦ P.real (B₁ p.1 ∩ {ω | X (j + k + 1) ω = p.2}) / P.real H₁
    let q₂ : (Fin (k + 1) → S × A) × S → ℝ :=
      fun p ↦ P.real (B₂ p.1 ∩ {ω | X (j + k + 1) ω = p.2}) / P.real H₂
    let α₁ : ((Fin (k + 1) → S × A) × S) → A → ℝ := fun p l ↦
      P.real ({ω | a (j + k + 1) ω = l} ∩ (B₁ p.1 ∩ {ω | X (j + k + 1) ω = p.2})) /
        P.real (B₁ p.1 ∩ {ω | X (j + k + 1) ω = p.2})
    let α₂ : ((Fin (k + 1) → S × A) × S) → A → ℝ := fun p l ↦
      P.real ({ω | a (j + k + 1) ω = l} ∩ (B₂ p.1 ∩ {ω | X (j + k + 1) ω = p.2})) /
        P.real (B₂ p.1 ∩ {ω | X (j + k + 1) ω = p.2})
    let α₀ : ((Fin (k + 1) → S × A) × S) → A → ℝ := fun p l ↦
      P.real ({ω | a (j + k + 1) ω = l} ∩
          (cmcWindowEvent X a j (k + 1) p.1 ∩ {ω | X (j + k + 1) ω = p.2})) /
        P.real (cmcWindowEvent X a j (k + 1) p.1 ∩ {ω | X (j + k + 1) ω = p.2})
    have hprod : ∑ p : (Fin (k + 1) → S × A) × S, ∑ l : A,
          |P.real ({ω | a (j + k + 1) ω = l} ∩ (B₁ p.1 ∩ {ω | X (j + k + 1) ω = p.2})) /
              P.real H₁ -
           P.real ({ω | a (j + k + 1) ω = l} ∩ (B₂ p.1 ∩ {ω | X (j + k + 1) ω = p.2})) /
              P.real H₂| =
        ∑ p : (Fin (k + 1) → S × A) × S, ∑ l : A, |q₁ p * α₁ p l - q₂ p * α₂ p l| :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [measureReal_inter_div_mul P _ _ H₁ (Set.inter_subset_left.trans Set.inter_subset_right),
          measureReal_inter_div_mul P _ _ H₂ (Set.inter_subset_left.trans Set.inter_subset_right)]
    rw [hprod]
    have hq_sum : ∀ (H : Set Ω), 0 < P.real H → ∑ p : (Fin (k + 1) → S × A) × S,
        P.real ((cmcWindowEvent X a j (k + 1) p.1 ∩ H) ∩ {ω | X (j + k + 1) ω = p.2}) /
          P.real H = 1 := fun H hH ↦ by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ w : Fin (k + 1) → S × A,
          ∑ s : S, P.real ((cmcWindowEvent X a j (k + 1) w ∩ H) ∩ {ω | X (j + k + 1) ω = s}) /
              P.real H = P.real (cmcWindowEvent X a j (k + 1) w ∩ H) / P.real H := fun w ↦ by
        rw [← Finset.sum_div]; simp_rw [Set.inter_comm (cmcWindowEvent X a j (k + 1) w ∩ H)]
        rw [sum_measureReal_inter_fiber_eq P (X (j + k + 1)) (hcmc.measurable_state _)]
      simp_rw [hinner, ← Finset.sum_div,
        sum_measureReal_cmcWindowEvent_inter X a hcmc.measurable_state hcmc.measurable_action P,
        div_self hH.ne']
    have hq_markov : ∀ s₀ l₀ w t,
        P.real ((cmcWindowEvent X a j (k + 1) w ∩
            ({ω | X i ω = s₀ ∧ a i ω = l₀} ∩ cmcPreHistoryEvent X a i h)) ∩
            {ω | X (j + k + 1) ω = t}) =
          M (w (Fin.last k)).2 (w (Fin.last k)).1 t *
            P.real (cmcWindowEvent X a j (k + 1) w ∩
              ({ω | X i ω = s₀ ∧ a i ω = l₀} ∩ cmcPreHistoryEvent X a i h)) := fun s₀ l₀ w t ↦ by
      have hE : MeasurableSet[ℱ (j + k)] (cmcWindowEvent X a j (k + 1) w ∩
          ({ω | X i ω = s₀ ∧ a i ω = l₀} ∩ cmcPreHistoryEvent X a i h)) := by
        rw [← cmcHistoryEvent_snoc_eq_inter]
        exact (Adapted.measurableSet_cmcWindowEvent hcmc.adapted_state hcmc.adapted_action
          (by omega) w).inter (ℱ.mono (by omega) _ (Adapted.measurableSet_cmcHistoryEvent
            hcmc.adapted_state hcmc.adapted_action i (Fin.snoc h (s₀, l₀))))
      exact cmc_measureReal_inter_next_state_of_adapted hcmc (j + k) hE
        (fun _ hω ↦ hω.1 (Fin.last k)) t
    have hq_tv : (1 / 2 : ℝ) * ∑ p : (Fin (k + 1) → S × A) × S, |q₁ p - q₂ p| =
        (1 / 2 : ℝ) * ∑ w : Fin (k + 1) → S × A,
          |P.real (B₁ w) / P.real H₁ - P.real (B₂ w) / P.real H₂| := by
      congr 1; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hterm : ∀ t : S, |q₁ (w, t) - q₂ (w, t)| =
          M (w (Fin.last k)).2 (w (Fin.last k)).1 t *
            |P.real (B₁ w) / P.real H₁ - P.real (B₂ w) / P.real H₂| := fun t ↦ by
        dsimp only [q₁, q₂, B₁, B₂]
        rw [hq_markov s₁ l₁ w t, hq_markov s₂ l₂ w t, mul_div_assoc, mul_div_assoc,
          ← mul_sub, abs_mul, abs_of_nonneg (hcmc.nonneg _ _ _)]
      simp_rw [hterm, ← Finset.sum_mul, hcmc.sum_eq_one, one_mul]
    have hγ_bd : ∀ s₀ l₀ (p : (Fin (k + 1) → S × A) × S),
        0 < P.real ((cmcWindowEvent X a j (k + 1) p.1 ∩
          ({ω | X i ω = s₀ ∧ a i ω = l₀} ∩ cmcPreHistoryEvent X a i h)) ∩
          {ω | X (j + k + 1) ω = p.2}) →
        (1 / 2 : ℝ) * ∑ l : A,
          |P.real ({ω | a (j + k + 1) ω = l} ∩ ((cmcWindowEvent X a j (k + 1) p.1 ∩
                ({ω | X i ω = s₀ ∧ a i ω = l₀} ∩ cmcPreHistoryEvent X a i h)) ∩
                {ω | X (j + k + 1) ω = p.2})) /
            P.real ((cmcWindowEvent X a j (k + 1) p.1 ∩
                ({ω | X i ω = s₀ ∧ a i ω = l₀} ∩ cmcPreHistoryEvent X a i h)) ∩
                {ω | X (j + k + 1) ω = p.2}) - α₀ p l| ≤
          cmcGammaMixing X a P (j + k + 1) (j - i) i := fun s₀ l₀ p hpos ↦ by
      have hlen : (j + k + 1) - (i + (j - i)) = k + 1 := by omega
      let h_mid : Fin ((j + k + 1) - (i + (j - i))) → S × A := fun r ↦ p.1 (Fin.cast hlen r)
      have hwin : cmcWindowEvent X a (i + (j - i)) ((j + k + 1) - (i + (j - i))) h_mid =
          cmcWindowEvent X a j (k + 1) p.1 := by
        ext ω; simp only [mem_cmcWindowEvent_iff, h_mid, show i + (j - i) = j by omega]
        exact ⟨fun hw r ↦ by simpa using hw (Fin.cast hlen.symm r),
          fun hw r ↦ by simpa using hw (Fin.cast hlen r)⟩
      have hset : cmcHistoryEvent X a i (Fin.snoc h (s₀, l₀)) ∩
          cmcWindowEvent X a (i + (j - i)) ((j + k + 1) - (i + (j - i))) h_mid ∩
            {ω | X (j + k + 1) ω = p.2} =
          (cmcWindowEvent X a j (k + 1) p.1 ∩
            ({ω | X i ω = s₀ ∧ a i ω = l₀} ∩ cmcPreHistoryEvent X a i h)) ∩
            {ω | X (j + k + 1) ω = p.2} := by
        rw [hwin, cmcHistoryEvent_snoc_eq_inter, Set.inter_comm (cmcWindowEvent X a j (k + 1) p.1)]
      have hle := le_cmcGammaMixing X a P (j + k + 1) (j - i) i
        (hcmc.measurable_action (j + k + 1)) p.2 h_mid (Fin.snoc h (s₀, l₀)) (hset.symm ▸ hpos)
      rw [hset] at hle; rwa [hwin] at hle
    have hstep := half_sum_abs_prod_sub_le (q₁ := q₁) (q₂ := q₂) (α₁ := α₁) (α₂ := α₂) (α₀ := α₀)
      (ε := cmcGammaMixing X a P (j + k + 1) (j - i) i)
      (fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
      (fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
      (hq_sum H₁ h1) (hq_sum H₂ h2)
      (fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
      (fun _ ↦ sum_measureReal_inter_fiber_div_le_one P (a (j + k + 1))
        (hcmc.measurable_action _) _)
      (fun p hp ↦ hγ_bd s₁ l₁ p ((div_pos_iff_of_pos_right h1).1 hp))
      (fun p hp ↦ hγ_bd s₂ l₂ p ((div_pos_iff_of_pos_right h2).1 hp))
    rw [hq_tv] at hstep; linarith

/-- **Exact TV telescoping bound for controlled Markov chains**: for any `i < j ≤ n`,
`\bar{η}_{i,j} ≤ θ_{i,j}^{\mathrm{hist}} + 2 * ∑_{p = j}^n γ_{p, j - i, i}`. -/
theorem cmcEtaBar_le_cmcThetaHistoryMixing_add_two_mul_sum
    (hcmc : IsControlledMarkovChain X a ℱ M P) [IsProbabilityMeasure P]
    {i j n : ℕ} (hij : i < j) (hjn : j ≤ n) :
    cmcEtaBar X a P i j n ≤
      cmcThetaHistoryMixing X a P i j +
        2 * ∑ p ∈ Finset.Icc j n, cmcGammaMixing X a P p (j - i) i := by
  classical
  have hrhs_nonneg : 0 ≤ cmcThetaHistoryMixing X a P i j +
      2 * ∑ p ∈ Finset.Icc j n, cmcGammaMixing X a P p (j - i) i :=
    add_nonneg (cmcThetaHistoryMixing_nonneg X a P i j)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ cmcGammaMixing_nonneg X a P p _ i))
  rw [cmcEtaBar_def]; refine Real.sSup_le ?_ hrhs_nonneg
  rintro _ ⟨T, s₁, s₂, l₁, l₂, h, h1, h2, rfl⟩
  let H₁ := {ω | X i ω = s₁ ∧ a i ω = l₁} ∩ cmcPreHistoryEvent X a i h
  let H₂ := {ω | X i ω = s₂ ∧ a i ω = l₂} ∩ cmcPreHistoryEvent X a i h
  let μ₁ : (Fin (n - j + 1) → S × A) → ℝ :=
    fun w ↦ P.real (cmcWindowEvent X a j (n - j + 1) w ∩ H₁) / P.real H₁
  let μ₂ : (Fin (n - j + 1) → S × A) → ℝ :=
    fun w ↦ P.real (cmcWindowEvent X a j (n - j + 1) w ∩ H₂) / P.real H₂
  let sT : Finset (Fin (n - j + 1) → S × A) := Finset.univ.filter (· ∈ T)
  have hunion : {ω | (fun r : Fin (n - j + 1) ↦ (X (j + r) ω, a (j + r) ω)) ∈ T} =
      ⋃ w ∈ sT, cmcWindowEvent X a j (n - j + 1) w := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, sT, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_cmcWindowEvent_iff]
    exact ⟨fun hω ↦ ⟨fun r ↦ (X (j + r) ω, a (j + r) ω), hω, fun _ ↦ ⟨rfl, rfl⟩⟩,
      fun ⟨w, hwT, hw⟩ ↦ by rwa [show (fun r : Fin (n - j + 1) ↦ (X (j + r) ω, a (j + r) ω)) = w
        from funext fun r ↦ Prod.ext (hw r).1 (hw r).2]⟩
  have hT_prob : ∀ H : Set Ω,
      P.real ({ω | (fun r : Fin (n - j + 1) ↦ (X (j + r) ω, a (j + r) ω)) ∈ T} ∩ H) =
        ∑ w ∈ sT, P.real (cmcWindowEvent X a j (n - j + 1) w ∩ H) := fun H ↦
    hunion ▸ measureReal_biUnion_inter_eq_sum P sT (cmcWindowEvent X a j (n - j + 1)) H
      (fun w _ ↦
        measurableSet_cmcWindowEvent X a hcmc.measurable_state hcmc.measurable_action _ _ w)
      (fun _ _ _ _ hne ↦ cmcWindowEvent_disjoint X a j (n - j + 1) hne)
  have hcoeff_eq : cmcEtaCoeff X a P i j n T s₁ s₂ l₁ l₂ h = |∑ w ∈ sT, (μ₁ w - μ₂ w)| := by
    rw [cmcEtaCoeff_def, Set.inter_assoc, Set.inter_assoc, hT_prob H₁, hT_prob H₂,
      Finset.sum_div, Finset.sum_div, Finset.sum_sub_distrib]
  have hsum_eq : ∑ w : Fin (n - j + 1) → S × A, μ₁ w = ∑ w : Fin (n - j + 1) → S × A, μ₂ w := by
    dsimp only [μ₁, μ₂]
    rw [← Finset.sum_div, ← Finset.sum_div,
      sum_measureReal_cmcWindowEvent_inter X a hcmc.measurable_state hcmc.measurable_action P,
      sum_measureReal_cmcWindowEvent_inter X a hcmc.measurable_state hcmc.measurable_action P,
      div_self h1.ne', div_self h2.ne']
  rw [hcoeff_eq]
  refine (abs_sum_sub_le_half_sum_abs hsum_eq sT).trans ?_
  have hbound := cmc_tv_window_le hcmc hij h s₁ s₂ l₁ l₂ h1 h2 (n - j)
  rwa [show j + (n - j) = n by omega] at hbound

/-- Finite-sum cumulative mixing norm bound: if every row sum of `cmcThetaHistoryMixing` up to
horizon `n` is bounded by `C_θ` and every double sum of `cmcGammaMixing` is bounded by `C / 2`,
then `cmcDeltaNorm X a P n ≤ C + C_θ + 1`. -/
theorem cmcDeltaNorm_le_of_sum_le
    (hcmc : IsControlledMarkovChain X a ℱ M P) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {C C_θ : ℝ}
    (hθ : ∀ i < n, ∑ j ∈ Finset.Ico (i + 1) n, cmcThetaHistoryMixing X a P i j ≤ C_θ)
    (hγ : ∀ i < n,
      ∑ j ∈ Finset.Ico (i + 1) n,
        ∑ p ∈ Finset.Icc j (n - 1), cmcGammaMixing X a P p (j - i) i ≤ C / 2) :
    cmcDeltaNorm X a P n ≤ C + C_θ + 1 := by
  have hn0 : 0 < n := by omega
  rw [cmcDeltaNorm_def, dite_eq_left hn0]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hstep : ∑ j ∈ Finset.Ico (i.1 + 1) n, cmcEtaBar X a P i.1 j (n - 1) ≤
      ∑ j ∈ Finset.Ico (i.1 + 1) n,
        (cmcThetaHistoryMixing X a P i.1 j +
          2 * ∑ p ∈ Finset.Icc j (n - 1), cmcGammaMixing X a P p (j - i.1) i.1) :=
    Finset.sum_le_sum fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      exact cmcEtaBar_le_cmcThetaHistoryMixing_add_two_mul_sum hcmc (by omega) (by omega)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep
  linarith [hθ i.1 i.2, hγ i.1 i.2]

/-- Series cumulative mixing norm bound: if the state-mixing series is uniformly bounded by `C_θ`
and the double action-mixing series is uniformly bounded by `C / 2`, then
`cmcDeltaNorm X a P n ≤ C + C_θ + 1` for all `n ≥ 1`. -/
theorem cmcDeltaNorm_le_of_tsum_le
    (hcmc : IsControlledMarkovChain X a ℱ M P) [IsProbabilityMeasure P] {C C_θ : ℝ}
    (hθ_sum : ∀ i, Summable (fun k : ℕ ↦ cmcThetaHistoryMixing X a P i (i + k + 1)))
    (hθ_le : ∀ i, ∑' k : ℕ, cmcThetaHistoryMixing X a P i (i + k + 1) ≤ C_θ)
    (hγ_inner : ∀ i k, Summable (fun r : ℕ ↦ cmcGammaMixing X a P (i + k + 1 + r) (k + 1) i))
    (hγ_outer : ∀ i,
      Summable (fun k : ℕ ↦ ∑' r : ℕ, cmcGammaMixing X a P (i + k + 1 + r) (k + 1) i))
    (hγ_le : ∀ i,
      ∑' k : ℕ, ∑' r : ℕ, cmcGammaMixing X a P (i + k + 1 + r) (k + 1) i ≤ C / 2)
    {n : ℕ} (hn : 1 ≤ n) :
    cmcDeltaNorm X a P n ≤ C + C_θ + 1 :=
  cmcDeltaNorm_le_of_sum_le hcmc hn
    (fun i _ ↦ (sum_Ico_theta_le_tsum X a P i n (hθ_sum i)).trans (hθ_le i))
    (fun i _ ↦ (sum_Ico_Icc_gamma_le_tsum X a P i (n - 1) n (hγ_inner i) (hγ_outer i)).trans
      (hγ_le i))

/-- One-indexed cumulative mixing norm bound under summable state and action mixing series:
`cmcDeltaNormOneIndexed X a P n ≤ C + C_θ + 1` for all `n ≥ 1`. -/
theorem cmcDeltaNormOneIndexed_le_of_tsum_le
    (hcmc : IsControlledMarkovChain X a ℱ M P) [IsProbabilityMeasure P] {C C_θ : ℝ}
    (hθ_sum : ∀ i, Summable (fun k : ℕ ↦ cmcThetaHistoryMixing X a P i (i + k + 1)))
    (hθ_le : ∀ i, ∑' k : ℕ, cmcThetaHistoryMixing X a P i (i + k + 1) ≤ C_θ)
    (hγ_inner : ∀ i k, Summable (fun r : ℕ ↦ cmcGammaMixing X a P (i + k + 1 + r) (k + 1) i))
    (hγ_outer : ∀ i,
      Summable (fun k : ℕ ↦ ∑' r : ℕ, cmcGammaMixing X a P (i + k + 1 + r) (k + 1) i))
    (hγ_le : ∀ i,
      ∑' k : ℕ, ∑' r : ℕ, cmcGammaMixing X a P (i + k + 1 + r) (k + 1) i ≤ C / 2)
    {n : ℕ} (hn : 1 ≤ n) :
    cmcDeltaNormOneIndexed X a P n ≤ C + C_θ + 1 := by
  have hn0 : 0 < n := by omega
  rw [cmcDeltaNormOneIndexed_def, dite_eq_left hn0]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hIcc_eq : Finset.Icc (i + 1) n = Finset.Ico (i + 1) (n + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc_eq]
  have hstep : ∑ j ∈ Finset.Ico (i + 1) (n + 1), cmcEtaBar X a P i j n ≤
      ∑ j ∈ Finset.Ico (i + 1) (n + 1),
        (cmcThetaHistoryMixing X a P i j +
          2 * ∑ p ∈ Finset.Icc j n, cmcGammaMixing X a P p (j - i) i) :=
    Finset.sum_le_sum fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      exact cmcEtaBar_le_cmcThetaHistoryMixing_add_two_mul_sum hcmc (by omega) (by omega)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep
  have h1 := (sum_Ico_theta_le_tsum X a P i (n + 1) (hθ_sum i)).trans (hθ_le i)
  have h2 := (sum_Ico_Icc_gamma_le_tsum X a P i n (n + 1) (hγ_inner i) (hγ_outer i)).trans
    (hγ_le i)
  linarith

/-- Uniform summability of history-conditioned state mixing and double action mixing implies
`HasBoundedEtaMixing X a P`. -/
theorem hasBoundedEtaMixing_of_tsum_le
    (hcmc : IsControlledMarkovChain X a ℱ M P) [IsProbabilityMeasure P] {C C_θ : ℝ}
    (hθ_sum : ∀ i, Summable (fun k : ℕ ↦ cmcThetaHistoryMixing X a P i (i + k + 1)))
    (hθ_le : ∀ i, ∑' k : ℕ, cmcThetaHistoryMixing X a P i (i + k + 1) ≤ C_θ)
    (hγ_inner : ∀ i k, Summable (fun r : ℕ ↦ cmcGammaMixing X a P (i + k + 1 + r) (k + 1) i))
    (hγ_outer : ∀ i,
      Summable (fun k : ℕ ↦ ∑' r : ℕ, cmcGammaMixing X a P (i + k + 1 + r) (k + 1) i))
    (hγ_le : ∀ i,
      ∑' k : ℕ, ∑' r : ℕ, cmcGammaMixing X a P (i + k + 1 + r) (k + 1) i ≤ C / 2) :
    HasBoundedEtaMixing X a P :=
  hasBoundedEtaMixing_of_cmcDeltaNorm_le fun _ hn ↦
    cmcDeltaNorm_le_of_tsum_le hcmc hθ_sum hθ_le hγ_inner hγ_outer hγ_le hn

end

end TVTelescopingBound

section MarkovControlDobrushin

/-- A non-stationary Markov control policy `π : ℕ → S → A → ℝ`: each `π i s` is a probability
distribution on `A`, and conditioned on any pre-history `H_0^{i-1} = h` and current state
`X_i = s`, the action `a_i` is drawn according to `π i s`. -/
def IsMarkovControl {Ω S A : Type*} [MeasurableSpace Ω] [Fintype A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (π : ℕ → S → A → ℝ) : Prop :=
  (∀ i s, (∀ l, 0 ≤ π i s l) ∧ ∑ l : A, π i s l = 1) ∧
  ∀ (i : ℕ) (h : Fin i → S × A) (s : S) (l : A),
    P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s ∧ a i ω = l}) =
      π i s l * P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s})

/-- Definitional unfolding for `IsMarkovControl`. -/
lemma isMarkovControl_def {Ω S A : Type*} [MeasurableSpace Ω] [Fintype A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (π : ℕ → S → A → ℝ) :
    IsMarkovControl X a P π ↔
      (∀ i s, (∀ l, 0 ≤ π i s l) ∧ ∑ l : A, π i s l = 1) ∧
      ∀ (i : ℕ) (h : Fin i → S × A) (s : S) (l : A),
        P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s ∧ a i ω = l}) =
          π i s l * P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s}) := Iff.rfl

/-- Characterization of `IsMarkovControl`. -/
@[simp, grind =]
lemma isMarkovControl_iff {Ω S A : Type*} [MeasurableSpace Ω] [Fintype A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) (π : ℕ → S → A → ℝ) :
    IsMarkovControl X a P π ↔
      (∀ i s, (∀ l, 0 ≤ π i s l) ∧ ∑ l : A, π i s l = 1) ∧
      ∀ (i : ℕ) (h : Fin i → S × A) (s : S) (l : A),
        P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s ∧ a i ω = l}) =
          π i s l * P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s}) := Iff.rfl

/-- Policy-free Markov action property: on every positive-probability pre-history cylinder
`H_0^{i-1} = h, X_i = s`, the conditional action law `P(a_i = l | H_0^{i-1} = h, X_i = s)` equals
`P(a_i = l | X_i = s)`. -/
def HasMarkovActions {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) : Prop :=
  ∀ (i : ℕ) (h : Fin i → S × A) (s : S) (l : A),
    0 < P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s}) →
    P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s ∧ a i ω = l}) /
      P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s}) =
    P.real {ω | X i ω = s ∧ a i ω = l} / P.real {ω | X i ω = s}

/-- Definitional unfolding for `HasMarkovActions`. -/
lemma hasMarkovActions_def {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) :
    HasMarkovActions X a P ↔
      ∀ (i : ℕ) (h : Fin i → S × A) (s : S) (l : A),
        0 < P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s}) →
        P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s ∧ a i ω = l}) /
          P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s}) =
        P.real {ω | X i ω = s ∧ a i ω = l} / P.real {ω | X i ω = s} := Iff.rfl

/-- Characterization of `HasMarkovActions`. -/
@[simp, grind =]
lemma hasMarkovActions_iff {Ω S A : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (P : Measure Ω) :
    HasMarkovActions X a P ↔
      ∀ (i : ℕ) (h : Fin i → S × A) (s : S) (l : A),
        0 < P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s}) →
        P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s ∧ a i ω = l}) /
          P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s}) =
        P.real {ω | X i ω = s ∧ a i ω = l} / P.real {ω | X i ω = s} := Iff.rfl

private lemma cmcPreHistoryEvent_disjoint {Ω S A : Type*}
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (p : ℕ) :
    Pairwise (Disjoint on cmcPreHistoryEvent X a p) := fun _ _ hne ↦ by
  dsimp only [Function.onFun]; rw [Set.disjoint_left]
  intro ω h1 h2; exact hne (funext fun r ↦ (h1 r).symm.trans (h2 r))

section FiniteStateMarkovActions
variable {Ω S A : Type*} [MeasurableSpace Ω]
  [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  {X : ℕ → Ω → S} {a : ℕ → Ω → A} {P : Measure Ω} [IsFiniteMeasure P]

private lemma isMarkovControl_measureReal_inter_state_action {π : ℕ → S → A → ℝ}
    (hX : ∀ m, Measurable (X m)) (ha : ∀ m, Measurable (a m)) (hπ : IsMarkovControl X a P π)
    (p : ℕ) (E : Set Ω)
    (hinv : ∀ ω₁ ω₂, (∀ r : Fin p, (X r ω₁, a r ω₁) = (X r ω₂, a r ω₂)) → (ω₁ ∈ E ↔ ω₂ ∈ E))
    (s : S) (l : A) :
    P.real (E ∩ {ω | X p ω = s ∧ a p ω = l}) = π p s l * P.real (E ∩ {ω | X p ω = s}) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let U : Finset (Fin p → S × A) :=
    Finset.univ.filter fun h ↦ ∃ ω ∈ E, ω ∈ cmcPreHistoryEvent X a p h
  have hE_eq : E = ⋃ h ∈ U, cmcPreHistoryEvent X a p h := by
    ext ω
    simp only [Set.mem_iUnion, U, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_cmcPreHistoryEvent_iff]
    exact ⟨fun hω ↦ ⟨fun r ↦ (X r ω, a r ω), ⟨ω, hω, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩,
      fun ⟨_, ⟨ω₀, hω₀E, hω₀h⟩, hωh⟩ ↦ (hinv ω₀ ω fun r ↦ (hω₀h r).trans (hωh r).symm).1 hω₀E⟩
  have hsum : ∀ B : Set Ω, P.real (E ∩ B) = ∑ h ∈ U, P.real (cmcPreHistoryEvent X a p h ∩ B) :=
    fun B ↦ hE_eq ▸ measureReal_biUnion_inter_eq_sum P U (cmcPreHistoryEvent X a p) B
      (fun h _ ↦ measurableSet_cmcPreHistoryEvent X a hX ha p h)
      (fun _ _ _ _ hne ↦ cmcPreHistoryEvent_disjoint X a p hne)
  rw [hsum, hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ ↦ hπ.2 p h s l

/-- Any Markov control satisfies the policy-free `HasMarkovActions` condition. -/
theorem IsMarkovControl.hasMarkovActions {π : ℕ → S → A → ℝ}
    (hX : ∀ m, Measurable (X m)) (ha : ∀ m, Measurable (a m))
    (hπ : IsMarkovControl X a P π) : HasMarkovActions X a P := fun i h s l hpos ↦ by
  have huniv := isMarkovControl_measureReal_inter_state_action hX ha hπ i Set.univ
    (fun _ _ _ ↦ Iff.rfl) s l
  rw [Set.univ_inter, Set.univ_inter] at huniv
  have hpos_s : 0 < P.real {ω | X i ω = s} :=
    hpos.trans_le (measureReal_mono Set.inter_subset_right)
  rw [hπ.2 i h s l, huniv, mul_div_cancel_right₀ _ hpos.ne', mul_div_cancel_right₀ _ hpos_s.ne']

/-- Equivalence between `HasMarkovActions` and existence of an explicit Markov policy
`IsMarkovControl`. -/
theorem hasMarkovActions_iff_exists_isMarkovControl [Nonempty A]
    (hX : ∀ m, Measurable (X m)) (ha : ∀ m, Measurable (a m)) :
    HasMarkovActions X a P ↔ ∃ π : ℕ → S → A → ℝ, IsMarkovControl X a P π := by
  classical
  refine ⟨fun hact ↦ ?_, fun ⟨_, hπ⟩ ↦ hπ.hasMarkovActions hX ha⟩
  let l₀ : A := Classical.arbitrary A
  let π : ℕ → S → A → ℝ := fun i s l ↦
    if 0 < P.real {ω | X i ω = s} then
      P.real {ω | X i ω = s ∧ a i ω = l} / P.real {ω | X i ω = s}
    else if l = l₀ then 1 else 0
  refine ⟨π, fun i s ↦ ⟨fun l ↦ ?_, ?_⟩, fun i h s l ↦ ?_⟩
  · dsimp only [π]
    split_ifs <;> [exact div_nonneg measureReal_nonneg measureReal_nonneg; norm_num; norm_num]
  · dsimp only [π]
    by_cases hs : 0 < P.real {ω | X i ω = s}
    · simp only [hs, ↓reduceIte]
      have hset : ∀ l : A, {ω | X i ω = s ∧ a i ω = l} = {ω | a i ω = l} ∩ {ω | X i ω = s} :=
        fun l ↦ by ext ω; simp [and_comm]
      simp_rw [hset]; exact sum_measureReal_inter_fiber_div_eq_one P (a i) (ha i) hs
    · simp [hs]
  · by_cases hpos : 0 < P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s})
    · have hs : 0 < P.real {ω | X i ω = s} :=
        hpos.trans_le (measureReal_mono Set.inter_subset_right)
      dsimp only [π]
      rw [ite_eq_left hs, ← hact i h s l hpos, div_mul_cancel₀ _ hpos.ne']
    · have h0 : P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s}) = 0 :=
        le_antisymm (not_lt.1 hpos) measureReal_nonneg
      have hsub : cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s ∧ a i ω = l} ⊆
          cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s} := fun _ hω ↦ ⟨hω.1, hω.2.1⟩
      have h0' : P.real (cmcPreHistoryEvent X a i h ∩ {ω | X i ω = s ∧ a i ω = l}) = 0 :=
        le_antisymm ((measureReal_mono hsub).trans_eq h0) measureReal_nonneg
      rw [h0, h0', mul_zero]

/-- Under a non-stationary Markov control, conditional action mixing vanishes identically:
`cmcGammaMixing X a P p j i = 0` for all `i < p` and all lags `j`. -/
theorem cmcGammaMixing_eq_zero_of_isMarkovControl {π : ℕ → S → A → ℝ}
    (hX : ∀ m, Measurable (X m)) (ha : ∀ m, Measurable (a m))
    (hπ : IsMarkovControl X a P π) {p j i : ℕ} (hi : i < p) :
    cmcGammaMixing X a P p j i = 0 := by
  refine le_antisymm ?_ (cmcGammaMixing_nonneg X a P p j i)
  rw [cmcGammaMixing_def]; refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨s_p, h_mid, h_past, hpos, rfl⟩
  let E₁ := cmcHistoryEvent X a i h_past ∩ cmcWindowEvent X a (i + j) (p - (i + j)) h_mid
  let E₂ := cmcWindowEvent X a (i + j) (p - (i + j)) h_mid
  have hinv₂ : ∀ ω₁ ω₂, (∀ r : Fin p, (X r ω₁, a r ω₁) = (X r ω₂, a r ω₂)) →
      (ω₁ ∈ E₂ ↔ ω₂ ∈ E₂) := fun ω₁ ω₂ heq ↦ by
    simp only [E₂, mem_cmcWindowEvent_iff]
    refine forall_congr' fun r ↦ ?_
    have hr : X (i + j + r) ω₁ = X (i + j + r) ω₂ ∧ a (i + j + r) ω₁ = a (i + j + r) ω₂ :=
      Prod.ext_iff.1 (heq ⟨i + j + r.1, by omega⟩)
    rw [hr.1, hr.2]
  have hinv₁ : ∀ ω₁ ω₂, (∀ r : Fin p, (X r ω₁, a r ω₁) = (X r ω₂, a r ω₂)) →
      (ω₁ ∈ E₁ ↔ ω₂ ∈ E₁) := fun ω₁ ω₂ heq ↦
    and_congr (forall_congr' fun r ↦ by rw [heq ⟨r.1, by omega⟩]) (hinv₂ ω₁ ω₂ heq)
  have hpos₂ : 0 < P.real (E₂ ∩ {ω | X p ω = s_p}) :=
    hpos.trans_le (measureReal_mono (Set.inter_subset_inter_left _ Set.inter_subset_right))
  have hterm : ∀ l : A,
      |P.real ({ω | a p ω = l} ∩ (E₁ ∩ {ω | X p ω = s_p})) / P.real (E₁ ∩ {ω | X p ω = s_p}) -
       P.real ({ω | a p ω = l} ∩ (E₂ ∩ {ω | X p ω = s_p})) / P.real (E₂ ∩ {ω | X p ω = s_p})| = 0 :=
    fun l ↦ by
      have hset : ∀ E : Set Ω, {ω | a p ω = l} ∩ (E ∩ {ω | X p ω = s_p}) =
          E ∩ {ω | X p ω = s_p ∧ a p ω = l} := fun E ↦ by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [hset E₁, hset E₂,
        isMarkovControl_measureReal_inter_state_action hX ha hπ p E₁ hinv₁ s_p l,
        isMarkovControl_measureReal_inter_state_action hX ha hπ p E₂ hinv₂ s_p l,
        mul_div_cancel_right₀ _ hpos.ne', mul_div_cancel_right₀ _ hpos₂.ne', sub_self, abs_zero]
  rw [Finset.sum_eq_zero fun l _ ↦ hterm l, mul_zero]

end FiniteStateMarkovActions

section DobrushinContraction
variable {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ} {M : A → S → S → ℝ} {P : Measure Ω}
  {π : ℕ → S → A → ℝ}

private lemma one_sub_card_mul_nonneg_of_isMarkovControl
    (hcmc : IsControlledMarkovChain X a ℱ M P) (hπ : IsMarkovControl X a P π)
    {M_min : ℝ} (hM_min : ∀ l s t, M_min ≤ M l s t) : 0 ≤ 1 - (Fintype.card S : ℝ) * M_min := by
  by_cases hS : Nonempty S
  · obtain ⟨s₀⟩ := hS
    have hA : Nonempty A := by
      by_contra hA; have h0 := (hπ.1 0 s₀).2; simp [not_nonempty_iff.1 hA] at h0
    obtain ⟨l₀⟩ := hA
    have hle : (Fintype.card S : ℝ) * M_min ≤ ∑ t : S, M l₀ s₀ t := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hM_min l₀ s₀ t
    linarith [hcmc.sum_eq_one l₀ s₀]
  · simp [Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hS)]

private lemma cmc_tv_state_le_pow_of_isMarkovControl (hcmc : IsControlledMarkovChain X a ℱ M P)
    [IsProbabilityMeasure P] (hπ : IsMarkovControl X a P π) {M_min : ℝ}
    (hM_min : ∀ l s t, M_min ≤ M l s t) {i : ℕ} {s₁ s₂ : S} {l₁ l₂ : A} {E₁ E₂ : Set Ω}
    (hE₁m : MeasurableSet[ℱ i] E₁) (hE₂m : MeasurableSet[ℱ i] E₂)
    (hE₁i : ∀ ω ∈ E₁, X i ω = s₁ ∧ a i ω = l₁) (hE₂i : ∀ ω ∈ E₂, X i ω = s₂ ∧ a i ω = l₂)
    (hE₁inv : ∀ m > i, ∀ ω₁ ω₂,
      (∀ r : Fin m, (X r ω₁, a r ω₁) = (X r ω₂, a r ω₂)) → (ω₁ ∈ E₁ ↔ ω₂ ∈ E₁))
    (hE₂inv : ∀ m > i, ∀ ω₁ ω₂,
      (∀ r : Fin m, (X r ω₁, a r ω₁) = (X r ω₂, a r ω₂)) → (ω₁ ∈ E₂ ↔ ω₂ ∈ E₂))
    (h1 : 0 < P.real E₁) (h2 : 0 < P.real E₂) (k : ℕ) :
    (1 / 2 : ℝ) * ∑ t : S,
      |P.real ({ω | X (i + k + 1) ω = t} ∩ E₁) / P.real E₁ -
       P.real ({ω | X (i + k + 1) ω = t} ∩ E₂) / P.real E₂| ≤
      (1 - (Fintype.card S : ℝ) * M_min) ^ (k + 1) := by
  have hρ0 := one_sub_card_mul_nonneg_of_isMarkovControl hcmc hπ hM_min
  induction k with
  | zero =>
    rw [add_zero, pow_one]
    have hq₁ : ∀ t : S, P.real ({ω | X (i + 1) ω = t} ∩ E₁) / P.real E₁ = M l₁ s₁ t := fun t ↦ by
      rw [Set.inter_comm, cmc_measureReal_inter_next_state_of_adapted hcmc i hE₁m hE₁i t,
        mul_div_cancel_right₀ _ h1.ne']
    have hq₂ : ∀ t : S, P.real ({ω | X (i + 1) ω = t} ∩ E₂) / P.real E₂ = M l₂ s₂ t := fun t ↦ by
      rw [Set.inter_comm, cmc_measureReal_inter_next_state_of_adapted hcmc i hE₂m hE₂i t,
        mul_div_cancel_right₀ _ h2.ne']
    simp_rw [hq₁, hq₂]
    exact half_sum_abs_le_one_sub_card_mul (hcmc.sum_eq_one l₁ s₁) (hcmc.sum_eq_one l₂ s₂)
      (hM_min l₁ s₁) (hM_min l₂ s₂)
  | succ k ih =>
    let m := i + k + 1
    let K : S → S → ℝ := fun s' t ↦ ∑ l' : A, π m s' l' * M l' s' t
    have hK1 : ∀ s', ∑ t : S, K s' t = 1 := fun s' ↦ by
      dsimp only [K]; rw [Finset.sum_comm]
      have hinner : ∀ l' : A, ∑ t : S, π m s' l' * M l' s' t = π m s' l' := fun l' ↦ by
        rw [← Finset.mul_sum, hcmc.sum_eq_one, mul_one]
      simp_rw [hinner]; exact (hπ.1 m s').2
    have hKc : ∀ s' t, M_min ≤ K s' t := fun s' t ↦
      calc M_min = (∑ l' : A, π m s' l') * M_min := by rw [(hπ.1 m s').2, one_mul]
        _ = ∑ l' : A, π m s' l' * M_min := Finset.sum_mul ..
        _ ≤ ∑ l' : A, π m s' l' * M l' s' t := Finset.sum_le_sum fun l' _ ↦
            mul_le_mul_of_nonneg_left (hM_min l' s' t) ((hπ.1 m s').1 l')
    have hck : ∀ E : Set Ω, MeasurableSet[ℱ i] E →
        (∀ ω₁ ω₂, (∀ r : Fin m, (X r ω₁, a r ω₁) = (X r ω₂, a r ω₂)) → (ω₁ ∈ E ↔ ω₂ ∈ E)) →
        ∀ t : S, P.real ({ω | X (m + 1) ω = t} ∩ E) =
          ∑ s' : S, P.real ({ω | X m ω = s'} ∩ E) * K s' t := fun E hEm hEinv t ↦ by
      have hsplit := sum_measureReal_inter_fiber_eq P (fun ω ↦ (X m ω, a m ω))
        ((hcmc.measurable_state m).prodMk (hcmc.measurable_action m)) ({ω | X (m + 1) ω = t} ∩ E)
      rw [← hsplit, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      dsimp only [K]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      have hset : {ω | (X m ω, a m ω) = (s', l')} ∩ ({ω | X (m + 1) ω = t} ∩ E) =
          (E ∩ {ω | X m ω = s' ∧ a m ω = l'}) ∩ {ω | X (m + 1) ω = t} := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.ext_iff]; tauto
      have hEm' : MeasurableSet[ℱ m] (E ∩ {ω | X m ω = s' ∧ a m ω = l'}) :=
        (ℱ.mono (by omega) _ hEm).inter (((hcmc.adapted_state m) (measurableSet_singleton s')).inter
          ((hcmc.adapted_action m) (measurableSet_singleton l')))
      rw [hset, cmc_measureReal_inter_next_state_of_adapted hcmc m hEm' (fun _ hω ↦ hω.2) t,
        isMarkovControl_measureReal_inter_state_action hcmc.measurable_state hcmc.measurable_action
          hπ m E hEinv s' l', Set.inter_comm E {ω | X m ω = s'}]
      ring
    have hstep_eq : ∀ E : Set Ω, MeasurableSet[ℱ i] E →
        (∀ ω₁ ω₂, (∀ r : Fin m, (X r ω₁, a r ω₁) = (X r ω₂, a r ω₂)) → (ω₁ ∈ E ↔ ω₂ ∈ E)) →
        ∀ t : S, P.real ({ω | X (i + (k + 1) + 1) ω = t} ∩ E) / P.real E =
          ∑ s' : S, (P.real ({ω | X m ω = s'} ∩ E) / P.real E) * K s' t := fun E hEm hEinv t ↦ by
      rw [show i + (k + 1) + 1 = m + 1 by omega, hck E hEm hEinv t, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hstep_eq E₁ hE₁m (hE₁inv m (by omega)), hstep_eq E₂ hE₂m (hE₂inv m (by omega))]
    have hsum_eq : ∑ s' : S, P.real ({ω | X m ω = s'} ∩ E₁) / P.real E₁ =
        ∑ s' : S, P.real ({ω | X m ω = s'} ∩ E₂) / P.real E₂ := by
      rw [sum_measureReal_inter_fiber_div_eq_one P (X m) (hcmc.measurable_state m) h1,
        sum_measureReal_inter_fiber_div_eq_one P (X m) (hcmc.measurable_state m) h2]
    calc (1 / 2 : ℝ) * ∑ t : S,
            |(∑ s' : S, P.real ({ω | X m ω = s'} ∩ E₁) / P.real E₁ * K s' t) -
             (∑ s' : S, P.real ({ω | X m ω = s'} ∩ E₂) / P.real E₂ * K s' t)|
        ≤ (1 - (Fintype.card S : ℝ) * M_min) * ((1 / 2 : ℝ) * ∑ s' : S,
              |P.real ({ω | X m ω = s'} ∩ E₁) / P.real E₁ -
               P.real ({ω | X m ω = s'} ∩ E₂) / P.real E₂|) :=
          half_sum_abs_dobrushin_step hsum_eq hK1 hKc
      _ ≤ (1 - (Fintype.card S : ℝ) * M_min) * (1 - (Fintype.card S : ℝ) * M_min) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left ih hρ0
      _ = (1 - (Fintype.card S : ℝ) * M_min) ^ (k + 2) := by ring

/-- **Dobrushin geometric contraction for history-conditioned state mixing**: under a controlled
Markov chain with a non-stationary Markov control and uniform minorization `M l s t ≥ M_min`,
`cmcThetaHistoryMixing X a P i j ≤ (1 - |S| * M_min) ^ (j - i)` for all `i < j`. -/
theorem cmcThetaHistoryMixing_le_pow_of_isMarkovControl (hcmc : IsControlledMarkovChain X a ℱ M P)
    [IsProbabilityMeasure P] (hπ : IsMarkovControl X a P π) {M_min : ℝ}
    (hM_min : ∀ l s t, M_min ≤ M l s t) {i j : ℕ} (hij : i < j) :
    cmcThetaHistoryMixing X a P i j ≤ (1 - (Fintype.card S : ℝ) * M_min) ^ (j - i) := by
  have hρ0 := one_sub_card_mul_nonneg_of_isMarkovControl hcmc hπ hM_min
  rw [cmcThetaHistoryMixing_def]; refine Real.sSup_le ?_ (pow_nonneg hρ0 _)
  rintro _ ⟨h, s₁, s₂, l₁, l₂, h1, h2, rfl⟩
  have hmeas : ∀ s l, MeasurableSet[ℱ i] ({ω | X i ω = s ∧ a i ω = l} ∩
      cmcPreHistoryEvent X a i h) := fun s l ↦ by
    rw [← cmcHistoryEvent_snoc_eq_inter]
    exact Adapted.measurableSet_cmcHistoryEvent hcmc.adapted_state hcmc.adapted_action i _
  have hinv : ∀ s l, ∀ m > i, ∀ ω₁ ω₂,
      (∀ r : Fin m, (X r ω₁, a r ω₁) = (X r ω₂, a r ω₂)) →
      (ω₁ ∈ {ω | X i ω = s ∧ a i ω = l} ∩ cmcPreHistoryEvent X a i h ↔
        ω₂ ∈ {ω | X i ω = s ∧ a i ω = l} ∩ cmcPreHistoryEvent X a i h) :=
    fun s l m hm ω₁ ω₂ heq ↦ by
      have hi : X i ω₁ = X i ω₂ ∧ a i ω₁ = a i ω₂ := Prod.ext_iff.1 (heq ⟨i, hm⟩)
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_cmcPreHistoryEvent_iff]
      rw [hi.1, hi.2]
      exact and_congr_right fun _ ↦ forall_congr' fun r ↦ by rw [heq ⟨r.1, by omega⟩]
  have hbound := cmc_tv_state_le_pow_of_isMarkovControl hcmc hπ hM_min (hmeas s₁ l₁) (hmeas s₂ l₂)
    (fun _ hω ↦ hω.1) (fun _ hω ↦ hω.1) (hinv s₁ l₁) (hinv s₂ l₂) h1 h2 (j - i - 1)
  rwa [show i + (j - i - 1) + 1 = j by omega, show j - i - 1 + 1 = j - i by omega] at hbound

/-- **Dobrushin geometric contraction for history-free state mixing**: under a controlled Markov
chain with a non-stationary Markov control and uniform minorization `M l s t ≥ M_min`,
`cmcThetaMixing X a P i j ≤ (1 - |S| * M_min) ^ (j - i)` for all `i < j`. -/
theorem cmcThetaMixing_le_pow_of_isMarkovControl (hcmc : IsControlledMarkovChain X a ℱ M P)
    [IsProbabilityMeasure P] (hπ : IsMarkovControl X a P π) {M_min : ℝ}
    (hM_min : ∀ l s t, M_min ≤ M l s t) {i j : ℕ} (hij : i < j) :
    cmcThetaMixing X a P i j ≤ (1 - (Fintype.card S : ℝ) * M_min) ^ (j - i) := by
  have hρ0 := one_sub_card_mul_nonneg_of_isMarkovControl hcmc hπ hM_min
  rw [cmcThetaMixing_def]; refine Real.sSup_le ?_ (pow_nonneg hρ0 _)
  rintro _ ⟨s₁, s₂, l₁, l₂, h1, h2, rfl⟩
  have hmeas : ∀ s l, MeasurableSet[ℱ i] {ω | X i ω = s ∧ a i ω = l} := fun s l ↦
    ((hcmc.adapted_state i) (measurableSet_singleton s)).inter
      ((hcmc.adapted_action i) (measurableSet_singleton l))
  have hinv : ∀ s l, ∀ m > i, ∀ ω₁ ω₂,
      (∀ r : Fin m, (X r ω₁, a r ω₁) = (X r ω₂, a r ω₂)) →
      (ω₁ ∈ {ω | X i ω = s ∧ a i ω = l} ↔ ω₂ ∈ {ω | X i ω = s ∧ a i ω = l}) :=
    fun s l m hm ω₁ ω₂ heq ↦ by
      have hi : X i ω₁ = X i ω₂ ∧ a i ω₁ = a i ω₂ := Prod.ext_iff.1 (heq ⟨i, hm⟩)
      simp only [Set.mem_ofPred_eq]; rw [hi.1, hi.2]
  have hbound := cmc_tv_state_le_pow_of_isMarkovControl hcmc hπ hM_min (hmeas s₁ l₁) (hmeas s₂ l₂)
    (fun _ hω ↦ hω) (fun _ hω ↦ hω) (hinv s₁ l₁) (hinv s₂ l₂) h1 h2 (j - i - 1)
  rwa [show i + (j - i - 1) + 1 = j by omega, show j - i - 1 + 1 = j - i by omega] at hbound

private lemma tsum_le_of_le_pow_succ {f : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf0 : ∀ k, 0 ≤ f k) (hfr : ∀ k, f k ≤ r ^ (k + 1)) :
    Summable f ∧ ∑' k : ℕ, f k ≤ r / (1 - r) := by
  have hgeom : Summable (fun k : ℕ ↦ r ^ (k + 1)) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one hr0 hr1).mul_left r
  have hsum : Summable f := Summable.of_nonneg_of_le hf0 hfr hgeom
  refine ⟨hsum, (hsum.tsum_le_tsum hfr hgeom).trans_eq ?_⟩
  simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring

/-- Cumulative geometric series bound for history-conditioned state mixing under Markov control:
`∑' k, cmcThetaHistoryMixing X a P i (i + k + 1) ≤ (1 - |S| * M_min) / (|S| * M_min)`. -/
theorem tsum_cmcThetaHistoryMixing_le_of_isMarkovControl [Nonempty S]
    (hcmc : IsControlledMarkovChain X a ℱ M P) [IsProbabilityMeasure P]
    (hπ : IsMarkovControl X a P π) {M_min : ℝ} (hM_pos : 0 < M_min)
    (hM_min : ∀ l s t, M_min ≤ M l s t) (i : ℕ) :
    Summable (fun k : ℕ ↦ cmcThetaHistoryMixing X a P i (i + k + 1)) ∧
      ∑' k : ℕ, cmcThetaHistoryMixing X a P i (i + k + 1) ≤
        (1 - (Fintype.card S : ℝ) * M_min) / ((Fintype.card S : ℝ) * M_min) := by
  have hρ0 := one_sub_card_mul_nonneg_of_isMarkovControl hcmc hπ hM_min
  have hρ1 : 1 - (Fintype.card S : ℝ) * M_min < 1 := by
    linarith [mul_pos (Nat.cast_pos.2 (Fintype.card_pos (α := S))) hM_pos]
  simpa only [show 1 - (1 - (Fintype.card S : ℝ) * M_min) = (Fintype.card S : ℝ) * M_min by ring]
    using tsum_le_of_le_pow_succ hρ0 hρ1 (fun _ ↦ cmcThetaHistoryMixing_nonneg X a P i _)
      (fun k ↦ by
        simpa only [show i + k + 1 - i = k + 1 by omega] using
          cmcThetaHistoryMixing_le_pow_of_isMarkovControl hcmc hπ hM_min (i := i)
            (j := i + k + 1) (by omega))

/-- Cumulative geometric series bound for history-free state mixing under Markov control:
`∑' k, cmcThetaMixing X a P i (i + k + 1) ≤ (1 - |S| * M_min) / (|S| * M_min)`. -/
theorem tsum_cmcThetaMixing_le_of_isMarkovControl [Nonempty S]
    (hcmc : IsControlledMarkovChain X a ℱ M P) [IsProbabilityMeasure P]
    (hπ : IsMarkovControl X a P π) {M_min : ℝ} (hM_pos : 0 < M_min)
    (hM_min : ∀ l s t, M_min ≤ M l s t) (i : ℕ) :
    Summable (fun k : ℕ ↦ cmcThetaMixing X a P i (i + k + 1)) ∧
      ∑' k : ℕ, cmcThetaMixing X a P i (i + k + 1) ≤
        (1 - (Fintype.card S : ℝ) * M_min) / ((Fintype.card S : ℝ) * M_min) := by
  have hρ0 := one_sub_card_mul_nonneg_of_isMarkovControl hcmc hπ hM_min
  have hρ1 : 1 - (Fintype.card S : ℝ) * M_min < 1 := by
    linarith [mul_pos (Nat.cast_pos.2 (Fintype.card_pos (α := S))) hM_pos]
  simpa only [show 1 - (1 - (Fintype.card S : ℝ) * M_min) = (Fintype.card S : ℝ) * M_min by ring]
    using tsum_le_of_le_pow_succ hρ0 hρ1 (fun _ ↦ cmcThetaMixing_nonneg X a P i _)
      (fun k ↦ by
        simpa only [show i + k + 1 - i = k + 1 by omega] using
          cmcThetaMixing_le_pow_of_isMarkovControl hcmc hπ hM_min (i := i)
            (j := i + k + 1) (by omega))

/-- Uniform Dobrushin bound on the cumulative weak-mixing norm under a non-stationary Markov
control and uniform minorization `M l s t ≥ M_min > 0`: `cmcDeltaNorm X a P n ≤ 1 / (|S| * M_min)`
for all `n ≥ 1`. -/
theorem cmcDeltaNorm_le_of_isMarkovControl [Nonempty S]
    (hcmc : IsControlledMarkovChain X a ℱ M P) [IsProbabilityMeasure P]
    (hπ : IsMarkovControl X a P π) {M_min : ℝ} (hM_pos : 0 < M_min)
    (hM_min : ∀ l s t, M_min ≤ M l s t) {n : ℕ} (hn : 1 ≤ n) :
    cmcDeltaNorm X a P n ≤ 1 / ((Fintype.card S : ℝ) * M_min) := by
  have hdM_pos : 0 < (Fintype.card S : ℝ) * M_min :=
    mul_pos (Nat.cast_pos.2 Fintype.card_pos) hM_pos
  have hγ0 : ∀ i k r, cmcGammaMixing X a P (i + k + 1 + r) (k + 1) i = 0 := fun i k r ↦
    cmcGammaMixing_eq_zero_of_isMarkovControl hcmc.measurable_state hcmc.measurable_action hπ
      (by omega)
  have hθ := fun i ↦ tsum_cmcThetaHistoryMixing_le_of_isMarkovControl hcmc hπ hM_pos hM_min i
  have hbd := cmcDeltaNorm_le_of_tsum_le hcmc (C := 0)
    (C_θ := (1 - (Fintype.card S : ℝ) * M_min) / ((Fintype.card S : ℝ) * M_min))
    (fun i ↦ (hθ i).1) (fun i ↦ (hθ i).2)
    (fun i k ↦ by simp_rw [hγ0 i k]; exact summable_zero)
    (fun i ↦ by simp_rw [hγ0 i, tsum_zero]; exact summable_zero)
    (fun i ↦ by simp_rw [hγ0 i, tsum_zero]; norm_num) hn
  refine hbd.trans_eq ?_; field_simp [hdM_pos.ne']; ring

/-- Every controlled Markov chain driven by a non-stationary Markov control with uniform positive
minorization `M l s t ≥ M_min > 0` satisfies `HasBoundedEtaMixing X a P`. -/
theorem hasBoundedEtaMixing_of_isMarkovControl [Nonempty S]
    (hcmc : IsControlledMarkovChain X a ℱ M P) [IsProbabilityMeasure P]
    (hπ : IsMarkovControl X a P π) {M_min : ℝ} (hM_pos : 0 < M_min)
    (hM_min : ∀ l s t, M_min ≤ M l s t) : HasBoundedEtaMixing X a P :=
  hasBoundedEtaMixing_of_cmcDeltaNorm_le fun _ hn ↦
    cmcDeltaNorm_le_of_isMarkovControl hcmc hπ hM_pos hM_min hn

end DobrushinContraction

end MarkovControlDobrushin

section PolicyTrajWitness

/-- Canonical Ionescu–Tulcea trajectory measure driven by a history-independent randomized policy
`π_step : ℕ → S → PMF A` and factored initial distribution satisfies `IsMarkovControl`. -/
theorem isMarkovControl_cmcPolicyTrajMeasure {S A : Type*}
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ₀ : PMF (S × A)) (π₀ : S → PMF A) (π_step : ℕ → S → PMF A)
    (M : A → S → S → ℝ) (hM : ∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t))
    (hμ₀ : ∀ s l, (μ₀ (s, l)).toReal = (π₀ s l).toReal * ∑ l' : A, (μ₀ (s, l')).toReal) :
    IsMarkovControl (fun n (ω : ℕ → S × A) ↦ (ω n).1) (fun n (ω : ℕ → S × A) ↦ (ω n).2)
      (cmcPolicyTrajMeasure μ₀ (fun n _ s ↦ π_step n s) M hM)
      (fun i s l ↦ if i = 0 then (π₀ s l).toReal else (π_step (i - 1) s l).toReal) := by
  let X : ℕ → (ℕ → S × A) → S := fun n ω ↦ (ω n).1
  let a : ℕ → (ℕ → S × A) → A := fun n ω ↦ (ω n).2
  let P := cmcPolicyTrajMeasure μ₀ (fun n _ s ↦ π_step n s) M hM
  have hcmc := isControlledMarkovChain_cmcPolicyTrajMeasure μ₀ (fun n _ s ↦ π_step n s) M hM
  have hpmf_sum : ∀ q : PMF A, ∑ l : A, (q l).toReal = 1 := fun q ↦ by
    rw [← ENNReal.toReal_sum (fun l _ ↦ q.apply_ne_top l),
      show ∑ l : A, q l = 1 by simpa using q.tsum_coe, ENNReal.toReal_one]
  refine ⟨fun i s ↦ ⟨fun l ↦ by dsimp only; split_ifs <;> exact ENNReal.toReal_nonneg,
    by dsimp only; split_ifs <;> exact hpmf_sum _⟩, fun i h s l ↦ ?_⟩
  cases i with
  | zero =>
    simp only [↓reduceIte, cmcPreHistoryEvent_zero, Set.univ_inter]
    have h0 : ∀ l' : A, P.real {ω | X 0 ω = s ∧ a 0 ω = l'} = (μ₀ (s, l')).toReal := fun l' ↦ by
      rw [show {ω | X 0 ω = s ∧ a 0 ω = l'} = cmcHistoryEvent X a 0 (fun _ ↦ (s, l')) by
        ext ω; simp [cmcHistoryEvent_zero, Prod.ext_iff],
        cmcPolicyTrajMeasure_measureReal_historyEvent_zero]
    have hs : P.real {ω | X 0 ω = s} = ∑ l' : A, (μ₀ (s, l')).toReal := by
      rw [← sum_measureReal_inter_fiber_eq P (a 0) (hcmc.measurable_action 0) {ω | X 0 ω = s}]
      exact Finset.sum_congr rfl fun l' _ ↦ by
        rw [show {ω | a 0 ω = l'} ∩ {ω | X 0 ω = s} = {ω | X 0 ω = s ∧ a 0 ω = l'} by
          ext ω; simp [and_comm], h0 l']
    rw [h0 l, hs, hμ₀ s l]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      cmcPreHistoryEvent_succ]
    let w' : Fin (k + 2) → S × A := Fin.snoc h (s, l)
    have hinit : Fin.init w' = h := by
      funext r; simp [w', Fin.init_def, Fin.snoc, Fin.val_castSucc, r.isLt]
    have hlast : w' ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = (s, l) := by simp [w', Fin.snoc]
    have hprev : w' ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ =
        h ⟨k, Nat.lt_succ_self k⟩ := by simp [w', Fin.snoc]
    have hstep := cmcPolicyTrajMeasure_measureReal_historyEvent_succ μ₀
      (fun n _ s ↦ π_step n s) M hM k w'
    rw [hinit, hlast, hprev, mul_assoc,
      ← cmc_measureReal_historyEvent_inter_next_state (hcmc := hcmc) k h s] at hstep
    rw [← cmcHistoryEvent_snoc]; exact hstep

/-- Concrete `[Nontrivial]` non-vacuity witness for `HasBoundedEtaMixing` on `Fin 2 × Fin 2`
constructed via `cmcPolicyTrajMeasure` with nontrivial action-dependent transitions (`M 0 0 1 ≠
M 1 0 1`), strictly positive uniform minorization (`M_min = 1 / 4`), and a state-dependent Markov
control policy. -/
theorem exists_nontrivial_hasBoundedEtaMixing :
    Nontrivial (Fin 2) ∧
      ∃ (X : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2) (a : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2)
        (ℱ : Filtration ℕ inferInstance) (M : Fin 2 → Fin 2 → Fin 2 → ℝ)
        (P : Measure (ℕ → Fin 2 × Fin 2)),
        IsProbabilityMeasure P ∧ IsControlledMarkovChain X a ℱ M P ∧
          M 0 0 1 ≠ M 1 0 1 ∧ HasBoundedEtaMixing X a P := by
  let M : Fin 2 → Fin 2 → Fin 2 → ℝ := fun l s t ↦
    if l = 0 then (if s = t then 2 / 3 else 1 / 3)
    else if s = 0 then 1 / 2 else if t = 0 then 1 / 4 else 3 / 4
  have hM : ∀ l : Fin 2, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t) := fun l ↦
    (isStochasticMatrix_iff _).2
      ⟨fun s t ↦ by fin_cases l <;> fin_cases s <;> fin_cases t <;> norm_num [M],
       fun s ↦ by fin_cases l <;> fin_cases s <;> norm_num [M, Fin.sum_univ_two]⟩
  have hM_min : ∀ l s t, (1 / 4 : ℝ) ≤ M l s t := fun l s t ↦ by
    fin_cases l <;> fin_cases s <;> fin_cases t <;> norm_num [M]
  let π_pmf : Fin 2 → PMF (Fin 2) := fun s ↦
    PMF.ofFintype (fun l ↦ ENNReal.ofReal (if s = l then 2 / 3 else 1 / 3)) (by
      rw [Fin.sum_univ_two]
      fin_cases s <;> rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num)
  let μ₀ : PMF (Fin 2 × Fin 2) :=
    PMF.ofFintype (fun p ↦ ENNReal.ofReal (1 / 2) * π_pmf p.1 p.2) (by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ s : Fin 2, ∑ l : Fin 2, ENNReal.ofReal (1 / 2) * π_pmf s l =
          ENNReal.ofReal (1 / 2) := fun s ↦ by
        rw [← Finset.mul_sum, show ∑ l : Fin 2, π_pmf s l = 1 by simpa using (π_pmf s).tsum_coe,
          mul_one]
      simp_rw [hrow]
      rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  have hμ₀ : ∀ s l, (μ₀ (s, l)).toReal = (π_pmf s l).toReal * ∑ l' : Fin 2, (μ₀ (s, l')).toReal :=
    fun s l ↦ by
      fin_cases s <;> fin_cases l <;>
        simp [μ₀, π_pmf, Fin.sum_univ_two, ENNReal.toReal_mul] <;> norm_num
  let P := cmcPolicyTrajMeasure μ₀ (fun _ _ s ↦ π_pmf s) M hM
  let X : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun n ω ↦ (ω n).1
  let a : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun n ω ↦ (ω n).2
  have hcmc := isControlledMarkovChain_cmcPolicyTrajMeasure μ₀ (fun _ _ s ↦ π_pmf s) M hM
  have hπ := isMarkovControl_cmcPolicyTrajMeasure μ₀ π_pmf (fun _ ↦ π_pmf) M hM hμ₀
  refine ⟨inferInstance, X, a, _, M, P, inferInstance, hcmc, by norm_num [M],
    hasBoundedEtaMixing_of_isMarkovControl hcmc hπ (by norm_num) hM_min⟩

end PolicyTrajWitness

end ProbabilityTheory
