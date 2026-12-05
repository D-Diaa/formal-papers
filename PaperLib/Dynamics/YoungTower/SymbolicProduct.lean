module

public import PaperLib.Dynamics.YoungTower.HyperbolicTower
public import Mathlib.Probability.ProductMeasure

import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Countable Symbolic-Product Gibbs–Markov Shifts and Two-Sided Hyperbolic Young Towers

Constructions under standard Lean axioms of countable one-sided full-branch Gibbs–Markov shifts
(`Dynamics.OneSidedSym`)
and two-sided countable symbolic-product hyperbolic Young towers (`Dynamics.TwoSidedSym`,
`Dynamics.SymbolicTower`) with non-singleton infinite stable and unstable leaves.

## Main declarations

- `Dynamics.discreteProbMeasure`, `Dynamics.OneSidedSym`, `Dynamics.OneSidedSym.shift`,
  `Dynamics.OneSidedSym.cyl`, `Dynamics.oneSidedProdMeasure`,
  `Dynamics.isFullBranchGibbsMarkov_oneSidedSym`.
- `Dynamics.TwoSidedSym`, `Dynamics.TwoSidedSym.shift`, `Dynamics.TwoSidedSym.ws`,
  `Dynamics.TwoSidedSym.wu`, `Dynamics.TwoSidedSym.proj`, `Dynamics.twoSidedProdMeasure`,
  `Dynamics.symbolicRoof`, `Dynamics.SymbolicTower`, `Dynamics.SymbolicTower.baseEmb`,
  `Dynamics.SymbolicTower.towerMap`, `Dynamics.isHyperbolicYoungTower_symbolicTower`,
  `Dynamics.infinite_ws_twoSidedSym`, `Dynamics.infinite_wu_twoSidedSym`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

open PaperLib.Dynamics

namespace Dynamics

private lemma measurable_of_discrete' {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun _ _ ↦ MeasurableSet.of_discrete

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)]

/-! ### Discrete Probability Measure on a Countable Alphabet -/

section DiscreteProb

variable {J : Type*} [MeasurableSpace J]

/-- Discrete probability measure `∑' j, ENNReal.ofReal (w j) • dirac j` on `J`. -/
noncomputable def discreteProbMeasure (w : J → ℝ) : Measure J :=
  Measure.sum fun j : J ↦ ENNReal.ofReal (w j) • Measure.dirac j

lemma discreteProbMeasure_def (w : J → ℝ) :
    discreteProbMeasure w = Measure.sum fun j : J ↦ ENNReal.ofReal (w j) • Measure.dirac j := rfl

lemma discreteProbMeasure_apply [DiscreteMeasurableSpace J] (w : J → ℝ) (S : Set J) :
    discreteProbMeasure w S = ∑' j : J, by
      classical exact if j ∈ S then ENNReal.ofReal (w j) else 0 := by
  classical
  rw [discreteProbMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun j ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases hj : j ∈ S <;> simp [hj]

@[simp] lemma discreteProbMeasure_singleton [DiscreteMeasurableSpace J] (w : J → ℝ) (j : J) :
    discreteProbMeasure w {j} = ENNReal.ofReal (w j) := by
  classical
  rw [discreteProbMeasure_apply, tsum_eq_single j] <;> simp +contextual

lemma isProbabilityMeasure_discreteProbMeasure [DiscreteMeasurableSpace J] {w : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hsum : HasSum w 1) : IsProbabilityMeasure (discreteProbMeasure w) := by
  classical
  refine ⟨?_⟩
  rw [discreteProbMeasure_apply]
  simp only [Set.mem_univ, ↓reduceIte]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

lemma integrable_discreteProbMeasure [DiscreteMeasurableSpace J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {g : J → ℝ} (hsum : Summable fun j ↦ w j * |g j|) :
    Integrable g (discreteProbMeasure w) := by
  refine ⟨(measurable_of_discrete' g).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, discreteProbMeasure_def, lintegral_sum_measure]
  have hterm : ∀ j : J, ∫⁻ x, ‖g x‖ₑ ∂(ENNReal.ofReal (w j) • Measure.dirac j) =
      ENNReal.ofReal (w j * |g j|) := fun j ↦ by
    rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_discrete' _), smul_eq_mul,
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (hw j)]
  simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hw j) (abs_nonneg _)) hsum]
  exact ENNReal.ofReal_lt_top

end DiscreteProb

/-! ### One-Sided Countable Full-Branch Gibbs–Markov Shift -/

section OneSidedShift

/-- One-sided sequence space `J ^ ℕ` tagged with contraction parameter `β ∈ (0, 1)`. -/
@[ext]
structure OneSidedSym (J : Type*) (β : Set.Ioo (0 : ℝ) 1) where
  /-- Underlying sequence `ℕ → J`. -/
  seq : ℕ → J

namespace OneSidedSym

variable {J : Type*} {β : Set.Ioo (0 : ℝ) 1}

/-- Left shift on `OneSidedSym J β`. -/
def shift (ω : OneSidedSym J β) : OneSidedSym J β := ⟨fun k ↦ ω.seq (k + 1)⟩

@[simp] lemma shift_seq (ω : OneSidedSym J β) (k : ℕ) : (shift ω).seq k = ω.seq (k + 1) := rfl

@[simp] lemma shift_iterate_seq (ω : OneSidedSym J β) (n k : ℕ) :
    (shift^[n] ω).seq k = ω.seq (k + n) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, shift_seq]; exact congrArg ω.seq (by omega)

/-- Time-0 cylinder partition piece `{ ω | ω.seq 0 = j }`. -/
def cyl (j : J) : Set (OneSidedSym J β) := { ω | ω.seq 0 = j }

@[simp, grind =] lemma mem_cyl_iff {j : J} {ω : OneSidedSym J β} :
    ω ∈ cyl j ↔ ω.seq 0 = j := Iff.rfl

lemma samePartitionPiece_cyl_iff (ω η : OneSidedSym J β) :
    samePartitionPiece (cyl (J := J) (β := β)) ω η ↔ ω.seq 0 = η.seq 0 :=
  ⟨fun ⟨_, h1, h2⟩ ↦ h1.trans h2.symm, fun h ↦ ⟨ω.seq 0, rfl, h.symm⟩⟩

lemma pairwise_disjoint_cyl : Pairwise (Disjoint on cyl (J := J) (β := β)) := fun _ _ hij ↦
  Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.symm.trans h2)

lemma iUnion_cyl : (⋃ j : J, cyl (J := J) (β := β) j) = Set.univ :=
  Set.eq_univ_of_forall fun ω ↦ Set.mem_iUnion.mpr ⟨ω.seq 0, rfl⟩

lemma natCast_le_separationTime_cyl_iff (ω η : OneSidedSym J β) (N : ℕ) :
    (N : ℕ∞) ≤ separationTime (shift (J := J) (β := β)) cyl ω η ↔ ∀ k < N, ω.seq k = η.seq k := by
  rw [natCast_le_separationTime_iff]
  simp only [samePartitionPiece_cyl_iff, shift_iterate_seq, zero_add]

lemma separationTime_cyl_eq_top_iff (ω η : OneSidedSym J β) :
    separationTime (shift (J := J) (β := β)) cyl ω η = ⊤ ↔ ω = η := by
  rw [separationTime_eq_top_iff]
  simp only [samePartitionPiece_cyl_iff, shift_iterate_seq, zero_add]
  exact ⟨fun h ↦ OneSidedSym.ext (funext h), fun h k ↦ congrArg (fun x ↦ x.seq k) h⟩

/-- Canonical symbolic ultrametric on `OneSidedSym J β`. -/
noncomputable instance instMetricSpace : MetricSpace (OneSidedSym J β) where
  dist := symbolicDist shift cyl β.1
  dist_self := symbolicDist_self iUnion_cyl β.1
  dist_comm := symbolicDist_symm shift cyl β.1
  dist_triangle := symbolicDist_triangle pairwise_disjoint_cyl β.2.1 β.2.2
  eq_of_dist_eq_zero h := (separationTime_cyl_eq_top_iff _ _).mp
    ((symbolicDist_eq_zero_iff β.2.1 _ _).mp h)

lemma dist_eq (ω η : OneSidedSym J β) : dist ω η = symbolicDist shift cyl β.1 ω η := rfl

lemma dist_le_one (ω η : OneSidedSym J β) : dist ω η ≤ 1 :=
  symbolicDist_le_one β.2.1.le β.2.2.le ω η

lemma dist_le_pow_iff (ω η : OneSidedSym J β) (N : ℕ) :
    dist ω η ≤ β.1 ^ N ↔ ∀ k < N, ω.seq k = η.seq k := by
  rw [dist_eq, symbolicDist_le_pow_iff β.2.1 β.2.2, natCast_le_separationTime_cyl_iff]

lemma seq_eq_of_dist_lt {ω η : OneSidedSym J β} {N : ℕ} (h : dist ω η < β.1 ^ N) :
    ∀ k ≤ N, ω.seq k = η.seq k := fun k hk ↦
  (natCast_le_separationTime_cyl_iff ω η (N + 1)).mp
    (by simpa [Nat.cast_add, Nat.cast_one] using le_separationTime_of_symbolicDist_lt β.2.1 β.2.2 h)
    k (Nat.lt_succ_of_le hk)

/-- Completeness of the symbolic ultrametric space `OneSidedSym J β`. -/
instance instCompleteSpace : CompleteSpace (OneSidedSym J β) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hstab : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, (u m).seq k = (u N).seq k := fun k ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (β.1 ^ k) (pow_pos β.2.1 k)
    exact ⟨N, fun m hm ↦ seq_eq_of_dist_lt (hN m hm N le_rfl) k le_rfl⟩
  let lim : OneSidedSym J β := ⟨fun k ↦ (u (Classical.choose (hstab k))).seq k⟩
  refine ⟨lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one β.2.1.le β.2.2).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨(Finset.range K).sup fun k ↦ Classical.choose (hstab k),
    fun m hm ↦ ((dist_le_pow_iff (u m) lim K).mpr fun k hk ↦ ?_).trans_lt hK⟩
  exact Classical.choose_spec (hstab k) m ((Finset.le_sup (f := fun j ↦ Classical.choose (hstab j))
    (Finset.mem_range.mpr hk)).trans hm)

/-- Separability of `OneSidedSym J β` for countable alphabet `J`. -/
instance instSeparableSpace [Countable J] : TopologicalSpace.SeparableSpace (OneSidedSym J β) := by
  by_cases hJ : Nonempty J
  · rcases hJ with ⟨j₀⟩
    let finSeq : List J → OneSidedSym J β := fun w ↦
      ⟨fun k ↦ if hlt : k < w.length then w[k]'hlt else j₀⟩
    refine ⟨⟨Set.range finSeq, Set.countable_range _, Metric.dense_iff.mpr fun ω r hr ↦ ?_⟩⟩
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one β.2.1.le β.2.2).eventually
      (gt_mem_nhds hr)).exists
    let w : List J := List.ofFn fun i : Fin n ↦ ω.seq i.1
    have hle : dist (finSeq w) ω ≤ β.1 ^ n := (dist_le_pow_iff (finSeq w) ω n).mpr fun k hk ↦ by
      have hwlen : w.length = n := by simp [w]
      simp [finSeq, hwlen, hk, w, List.getElem_ofFn]
    exact ⟨finSeq w, Metric.mem_ball.mpr (hle.trans_lt hn), Set.mem_range_self w⟩
  · have : IsEmpty (OneSidedSym J β) := ⟨fun ω ↦ hJ ⟨ω.seq 0⟩⟩; infer_instance

/-- Product σ-algebra on `OneSidedSym J β`, pulled back along `OneSidedSym.seq`. -/
instance instMeasurableSpace [MeasurableSpace J] : MeasurableSpace (OneSidedSym J β) :=
  MeasurableSpace.comap OneSidedSym.seq MeasurableSpace.pi

lemma measurable_seq [MeasurableSpace J] : Measurable (OneSidedSym.seq (J := J) (β := β)) :=
  comap_measurable OneSidedSym.seq

lemma measurable_mk [MeasurableSpace J] : Measurable (OneSidedSym.mk (J := J) (β := β)) :=
  measurable_iff_comap_le.mpr (by
    rw [instMeasurableSpace, MeasurableSpace.comap_comp]
    change MeasurableSpace.comap id MeasurableSpace.pi ≤ MeasurableSpace.pi
    rw [MeasurableSpace.comap_id])

lemma measurable_eval [MeasurableSpace J] (k : ℕ) :
    Measurable fun ω : OneSidedSym J β ↦ ω.seq k := (measurable_pi_apply k).comp measurable_seq

/-- For any countable discrete alphabet `J`, the product σ-algebra on `OneSidedSym J β` coincides
with the Borel σ-algebra of its symbolic ultrametric. -/
instance instBorelSpace [Countable J] [MeasurableSpace J] [DiscreteMeasurableSpace J] :
    BorelSpace (OneSidedSym J β) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · change MeasurableSpace.comap OneSidedSym.seq MeasurableSpace.pi ≤ borel (OneSidedSym J β)
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]; refine iSup_le fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]; rintro _ ⟨V, _, rfl⟩
    have hopen : IsOpen ((fun b : ℕ → J ↦ b k) ∘ OneSidedSym.seq ⁻¹' V : Set (OneSidedSym J β)) :=
      Metric.isOpen_iff.mpr fun ω hω ↦ ⟨β.1 ^ k, pow_pos β.2.1 k, fun η hη ↦ by
        have heq : η.seq k = ω.seq k :=
          seq_eq_of_dist_lt (by simpa [Metric.mem_ball] using hη) k le_rfl
        change η.seq k ∈ V; rwa [heq]⟩
    exact MeasurableSpace.measurableSet_generateFrom hopen
  · refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    let cylOf : List J → Set (OneSidedSym J β) := fun w ↦
      { ω | ∀ k (hk : k < w.length), ω.seq k = w[k]'hk }
    have hcyl_meas : ∀ w : List J, MeasurableSet (cylOf w) := fun w ↦ by
      rw [show cylOf w = ⋂ k : Fin w.length, (fun ω : OneSidedSym J β ↦ ω.seq k.1) ⁻¹' {w[k.1]}
        from Set.ext fun ω ↦ by simp [cylOf, Fin.forall_iff]]
      exact MeasurableSet.iInter fun k ↦ (measurable_eval k.1) MeasurableSet.of_discrete
    have hU_eq : U = ⋃ w : { w : List J // cylOf w ⊆ U }, cylOf w.1 := by
      refine Set.Subset.antisymm (fun ω hω ↦ ?_) (Set.iUnion_subset fun w ↦ w.2)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU ω hω
      obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one β.2.1.le β.2.2).eventually
        (gt_mem_nhds hε)).exists
      let w : List J := List.ofFn fun i : Fin n ↦ ω.seq i.1
      have hwlen : w.length = n := List.length_ofFn
      have hwsub : cylOf w ⊆ U := fun η hη ↦ hball <| Metric.mem_ball.mpr <|
        ((dist_le_pow_iff η ω n).mpr fun k hk ↦ by
          have hstep := hη k (hwlen.symm ▸ hk); simpa only [w, List.getElem_ofFn] using hstep
        ).trans_lt hn
      exact Set.mem_iUnion.mpr ⟨⟨w, hwsub⟩, fun k hk ↦ by
        change ω.seq k = w[k]'hk; simp only [w, List.getElem_ofFn]⟩
    rw [hU_eq]; exact MeasurableSet.iUnion fun w ↦ hcyl_meas w.1

lemma measurable_shift [MeasurableSpace J] : Measurable (shift (J := J) (β := β)) :=
  measurable_mk.comp (Measurable.of_eval fun k ↦ measurable_eval (k + 1))

lemma measurableSet_cyl [MeasurableSpace J] [DiscreteMeasurableSpace J] (j : J) :
    MeasurableSet (cyl (J := J) (β := β) j) :=
  (measurable_eval 0) (MeasurableSet.of_discrete (s := {j}))

lemma bijOn_shift_cyl (j : J) : Set.BijOn (shift (J := J) (β := β)) (cyl j) Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun ω hω η hη hsh ↦ OneSidedSym.ext (funext fun k ↦ ?_),
    fun y _ ↦ ⟨⟨fun k ↦ match k with | 0 => j | k + 1 => y.seq k⟩, rfl, OneSidedSym.ext rfl⟩⟩
  cases k with | zero => exact hω.trans hη.symm | succ k => exact congrArg (fun x ↦ x.seq k) hsh

end OneSidedSym

/-- Canonical i.i.d. product probability measure on `OneSidedSym J β` with marginal weights `w`. -/
noncomputable def oneSidedProdMeasure {J : Type*} [MeasurableSpace J]
    {β : Set.Ioo (0 : ℝ) 1} (w : J → ℝ) : Measure (OneSidedSym J β) :=
  (Measure.infinitePi (fun _ : ℕ ↦ discreteProbMeasure w)).map OneSidedSym.mk

lemma oneSidedProdMeasure_def {J : Type*} [MeasurableSpace J]
    {β : Set.Ioo (0 : ℝ) 1} (w : J → ℝ) :
    oneSidedProdMeasure (β := β) w =
      (Measure.infinitePi (fun _ : ℕ ↦ discreteProbMeasure w)).map OneSidedSym.mk := rfl

lemma isProbabilityMeasure_oneSidedProdMeasure {J : Type*} [MeasurableSpace J]
    [DiscreteMeasurableSpace J] {β : Set.Ioo (0 : ℝ) 1} {w : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hsum : HasSum w 1) :
    IsProbabilityMeasure (oneSidedProdMeasure (β := β) w) := by
  have : IsProbabilityMeasure (discreteProbMeasure w) :=
    isProbabilityMeasure_discreteProbMeasure hw hsum
  exact ⟨by rw [oneSidedProdMeasure_def, Measure.map_apply OneSidedSym.measurable_mk
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma infinitePi_nat_cyl_inter_shift {J : Type*} [MeasurableSpace J]
    [DiscreteMeasurableSpace J] {μJ : Measure J} [IsProbabilityMeasure μJ]
    (j : J) {B : Set (ℕ → J)} (hB : MeasurableSet B) :
    Measure.infinitePi (fun _ : ℕ ↦ μJ) ({ ω | ω 0 = j } ∩ (fun ω k ↦ ω (k + 1)) ⁻¹' B) =
      μJ {j} * Measure.infinitePi (fun _ : ℕ ↦ μJ) B := by
  let μ := Measure.infinitePi (fun _ : ℕ ↦ μJ)
  have hind : iIndepFun (fun (k : ℕ) (ω : ℕ → J) ↦ ω k) μ :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hdisj : Disjoint ({0} : Set ℕ) { k : ℕ | 0 < k } :=
    Set.disjoint_left.mpr fun k hk1 hk2 ↦ by simp at hk1 hk2; omega
  have hind_pair : IndepFun (fun ω : ℕ → J ↦ ω 0) (fun ω : ℕ → J ↦ fun k : ℕ ↦ ω (k + 1)) μ :=
    (hind.indepFun_set ({0} : Set ℕ) { k : ℕ | 0 < k } hdisj fun _ ↦ measurable_pi_apply _).comp
      (φ := fun g : ({0} : Set ℕ) → J ↦ g ⟨0, rfl⟩)
      (ψ := fun g : ({ k : ℕ | 0 < k } : Set ℕ) → J ↦ fun k ↦ g ⟨k + 1, Nat.succ_pos k⟩)
      (measurable_pi_apply _) (Measurable.of_eval fun k ↦ measurable_pi_apply _)
  have hmeas_shift : Measurable (fun ω : ℕ → J ↦ fun k : ℕ ↦ ω (k + 1)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)
  have h1 := hind_pair.measure_inter_preimage_eq_mul {j} B MeasurableSet.of_discrete hB
  have h0 : μ ((fun ω : ℕ → J ↦ ω 0) ⁻¹' {j}) = μJ {j} := by
    rw [← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
      Measure.infinitePi_map_eval]
  have hsh : μ ((fun ω : ℕ → J ↦ fun k : ℕ ↦ ω (k + 1)) ⁻¹' B) = μ B := by
    rw [← Measure.map_apply hmeas_shift hB,
      Measure.map_infinitePi_infinitePi_of_inj (f := Nat.succ) Nat.succ_injective]
  rw [h0, hsh] at h1; exact h1

/-- **One-sided countable full-branch Gibbs–Markov shift**: for any countable nonempty discrete
alphabet `J`, `β ∈ (0, 1)`, and strictly positive weights `w : J → ℝ` summing to `1`, the left
shift on `OneSidedSym J β` with cylinder partition `OneSidedSym.cyl` and product measure
`oneSidedProdMeasure w` is a full-branch Gibbs–Markov map. -/
theorem isFullBranchGibbsMarkov_oneSidedSym {J : Type*} [Countable J] [Nonempty J]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (β : Set.Ioo (0 : ℝ) 1) {w : J → ℝ} (hw : ∀ j, 0 < w j) (hsum : HasSum w 1) :
    IsFullBranchGibbsMarkov (OneSidedSym.shift (J := J) (β := β))
      (oneSidedProdMeasure w) (oneSidedProdMeasure w)
      (OneSidedSym.cyl (J := J) (β := β)) β.1 := by
  have : IsProbabilityMeasure (discreteProbMeasure w) :=
    isProbabilityMeasure_discreteProbMeasure (fun j ↦ (hw j).le) hsum
  have : IsProbabilityMeasure (oneSidedProdMeasure (β := β) w) :=
    isProbabilityMeasure_oneSidedProdMeasure (fun j ↦ (hw j).le) hsum
  have hcyl_meas : ∀ j (B : Set (OneSidedSym J β)), MeasurableSet B →
      oneSidedProdMeasure (β := β) w (OneSidedSym.cyl j ∩ OneSidedSym.shift ⁻¹' B) =
        ENNReal.ofReal (w j) * oneSidedProdMeasure (β := β) w B := fun j B hB ↦ by
    rw [oneSidedProdMeasure_def, Measure.map_apply OneSidedSym.measurable_mk
        ((OneSidedSym.measurableSet_cyl j).inter (OneSidedSym.measurable_shift hB)),
      Measure.map_apply OneSidedSym.measurable_mk hB]
    exact (infinitePi_nat_cyl_inter_shift j (OneSidedSym.measurable_mk hB)).trans
      (by rw [discreteProbMeasure_singleton])
  have hmp_shift : MeasurePreserving (OneSidedSym.shift (J := J) (β := β))
      (oneSidedProdMeasure w) (oneSidedProdMeasure w) := by
    refine ⟨OneSidedSym.measurable_shift, Measure.ext fun B hB ↦ ?_⟩
    rw [Measure.map_apply OneSidedSym.measurable_shift hB,
      show OneSidedSym.shift (J := J) (β := β) ⁻¹' B =
        ⋃ j : J, OneSidedSym.cyl j ∩ OneSidedSym.shift ⁻¹' B from by ext ω; simp,
      measure_iUnion (fun i j hij ↦ (OneSidedSym.pairwise_disjoint_cyl hij).mono
        Set.inter_subset_left Set.inter_subset_left)
      (fun j ↦ (OneSidedSym.measurableSet_cyl j).inter (OneSidedSym.measurable_shift hB))]
    simp_rw [hcyl_meas _ B hB, ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hw j).le) hsum.summable, hsum.tsum_eq,
      ENNReal.ofReal_one, one_mul]
  refine
    { beta_pos := β.2.1, beta_lt_one := β.2.2
      measurable_f := OneSidedSym.measurable_shift
      measurableSet_piece := OneSidedSym.measurableSet_cyl
      pairwise_disjoint := OneSidedSym.pairwise_disjoint_cyl
      iUnion_piece := OneSidedSym.iUnion_cyl, isFiniteMeasure_ref := inferInstance
      measure_piece_pos := fun j ↦ by
        have h := hcyl_meas j Set.univ MeasurableSet.univ
        simp only [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at h
        rw [h]; exact ENNReal.ofReal_pos.mpr (hw j)
      separates_points := fun _ _ h ↦ (OneSidedSym.separationTime_cyl_eq_top_iff _ _).mp h
      dist_eq_symbolic := fun _ _ ↦ rfl, bijOn_piece := OneSidedSym.bijOn_shift_cyl
      exists_jacobian := ⟨fun ω ↦ w (ω.seq 0), 0,
        (measurable_of_discrete' w).comp (OneSidedSym.measurable_eval 0),
        le_rfl, fun ω ↦ hw (ω.seq 0),
        fun j x hx y hy ↦ by simp [OneSidedSym.mem_cyl_iff.mp hx, OneSidedSym.mem_cyl_iff.mp hy],
        fun j g hg B hB ↦ by
          rw [hcyl_meas j B hB, ← setLIntegral_const B (ENNReal.ofReal (w j))]
          refine setLIntegral_congr_fun hB fun y _ ↦ ?_
          rcases (OneSidedSym.bijOn_shift_cyl (β := β) j).surjOn (Set.mem_univ y) with ⟨x, hx, rfl⟩
          rw [hg.1 hx]
          exact congrArg (fun a ↦ ENNReal.ofReal (w a)) (OneSidedSym.mem_cyl_iff.mp hx).symm⟩
      isProbabilityMeasure_inv := inferInstance, measurePreserving_inv := hmp_shift
      exists_density := ⟨fun _ ↦ 1, 1, 1, measurable_const, zero_lt_one, le_rfl,
        fun _ ↦ ⟨le_rfl, le_rfl⟩, by simp⟩ }

end OneSidedShift

/-! ### Two-Sided Countable Symbolic-Product Hyperbolic Young Tower -/

section TwoSidedShift

/-- Two-sided sequence space `J ^ ℤ` tagged with contraction parameter `β ∈ (0, 1)`. -/
@[ext]
structure TwoSidedSym (J : Type*) (β : Set.Ioo (0 : ℝ) 1) where
  /-- Underlying bi-infinite sequence `ℤ → J`. -/
  seq : ℤ → J

namespace TwoSidedSym

variable {J : Type*} {β : Set.Ioo (0 : ℝ) 1}

/-- Two-sided left shift `ξ ↦ (k ↦ ξ (k + 1))`. -/
def shift (ξ : TwoSidedSym J β) : TwoSidedSym J β := ⟨fun k ↦ ξ.seq (k + 1)⟩

@[simp] lemma shift_seq (ξ : TwoSidedSym J β) (k : ℤ) : (shift ξ).seq k = ξ.seq (k + 1) := rfl

@[simp] lemma shift_iterate_seq (ξ : TwoSidedSym J β) (n : ℕ) (k : ℤ) :
    (shift^[n] ξ).seq k = ξ.seq (k + n) := by
  induction n generalizing ξ with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, shift_seq]; exact congrArg ξ.seq (by omega)

/-- Quotient projection `TwoSidedSym J β → OneSidedSym J β`, keeping nonnegative coordinates. -/
def proj (ξ : TwoSidedSym J β) : OneSidedSym J β := ⟨fun k : ℕ ↦ ξ.seq k⟩

/-- Folding map `TwoSidedSym J β ≃ OneSidedSym (J × J) β` sending `ξ` to `k ↦ (ξ k, ξ (-k - 1))`.
-/
def fold (ξ : TwoSidedSym J β) : OneSidedSym (J × J) β :=
  ⟨fun k : ℕ ↦ (ξ.seq k, ξ.seq (-(k : ℤ) - 1))⟩

/-- Inverse unfolding map `OneSidedSym (J × J) β → TwoSidedSym J β`. -/
def unfold (ω : OneSidedSym (J × J) β) : TwoSidedSym J β :=
  ⟨fun z : ℤ ↦ if 0 ≤ z then (ω.seq z.toNat).1 else (ω.seq (-z - 1).toNat).2⟩

lemma unfold_fold (ξ : TwoSidedSym J β) : unfold (fold ξ) = ξ :=
  TwoSidedSym.ext <| funext fun z ↦ by
    by_cases hz : 0 ≤ z
    · simp [unfold, fold, hz]
    · simp only [unfold, fold, hz, ↓reduceIte]; exact congrArg ξ.seq (by omega)

lemma fold_unfold (ω : OneSidedSym (J × J) β) : fold (unfold ω) = ω :=
  OneSidedSym.ext <| funext fun k ↦ by
    have hneg : ¬ (0 : ℤ) ≤ -(k : ℤ) - 1 := by omega
    have hto : (-(-(k : ℤ) - 1) - 1).toNat = k := by omega
    simp only [fold, unfold, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, hneg, hto]

/-- Bijection `TwoSidedSym J β ≃ OneSidedSym (J × J) β`. -/
def foldEquiv : TwoSidedSym J β ≃ OneSidedSym (J × J) β where
  toFun := fold; invFun := unfold; left_inv := unfold_fold; right_inv := fold_unfold

@[simp] lemma proj_seq (ξ : TwoSidedSym J β) (k : ℕ) : (proj ξ).seq k = ξ.seq k := rfl

lemma semiconj_proj : Function.Semiconj (proj (J := J) (β := β)) shift OneSidedSym.shift :=
  fun _ ↦ OneSidedSym.ext (funext fun k ↦ by simp [proj, shift, Nat.cast_add])

lemma surjective_proj [Nonempty J] : Function.Surjective (proj (J := J) (β := β)) := fun ω ↦ by
  rcases ‹Nonempty J› with ⟨j₀⟩
  exact ⟨⟨fun k : ℤ ↦ if 0 ≤ k then ω.seq k.toNat else j₀⟩,
    OneSidedSym.ext (funext fun k ↦ by simp [proj])⟩

/-- Stable leaf `{ η | ∀ k : ℕ, η.seq k = ξ.seq k }` (matching nonnegative coordinates). -/
def ws (ξ : TwoSidedSym J β) : Set (TwoSidedSym J β) := { η | ∀ k : ℕ, η.seq k = ξ.seq k }

/-- Unstable leaf `{ η | ∀ k : ℕ, η.seq (-k - 1) = ξ.seq (-k - 1) }` (matching negative coords). -/
def wu (ξ : TwoSidedSym J β) : Set (TwoSidedSym J β) :=
  { η | ∀ k : ℕ, η.seq (-(k : ℤ) - 1) = ξ.seq (-(k : ℤ) - 1) }

@[simp, grind =] lemma mem_ws_iff {ξ η : TwoSidedSym J β} :
    η ∈ ws ξ ↔ ∀ k : ℕ, η.seq k = ξ.seq k := Iff.rfl

@[simp, grind =] lemma mem_wu_iff {ξ η : TwoSidedSym J β} :
    η ∈ wu ξ ↔ ∀ k : ℕ, η.seq (-(k : ℤ) - 1) = ξ.seq (-(k : ℤ) - 1) := Iff.rfl

lemma proj_eq_iff (ξ η : TwoSidedSym J β) : proj ξ = proj η ↔ η ∈ ws ξ := by
  simp [OneSidedSym.ext_iff, funext_iff, proj, mem_ws_iff, eq_comm]

lemma product_structure (ξ η : TwoSidedSym J β) : ∃! ζ : TwoSidedSym J β, ζ ∈ ws ξ ∧ ζ ∈ wu η := by
  refine ⟨⟨fun k : ℤ ↦ if 0 ≤ k then ξ.seq k else η.seq k⟩, ⟨fun k ↦ by simp, fun k ↦ ?_⟩, ?_⟩
  · have hneg : ¬ (0 : ℤ) ≤ -(k : ℤ) - 1 := by omega
    simp only [hneg, ↓reduceIte]
  · rintro ζ ⟨hws, hwu⟩; refine TwoSidedSym.ext (funext fun k ↦ ?_)
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte]; have := hws k.toNat; rwa [Int.toNat_of_nonneg hk] at this
    · simp only [hk, ↓reduceIte]; have := hwu (-k - 1).toNat
      rwa [show -((-k - 1).toNat : ℤ) - 1 = k by omega] at this

/-- Canonical two-sided symbolic ultrametric on `TwoSidedSym J β`, pulled back along `foldEquiv`.
-/
noncomputable instance instMetricSpace : MetricSpace (TwoSidedSym J β) :=
  MetricSpace.induced fold foldEquiv.injective inferInstance

lemma dist_eq (ξ η : TwoSidedSym J β) : dist ξ η = dist (fold ξ) (fold η) := rfl

lemma isometry_fold : Isometry (fold (J := J) (β := β)) := fun _ _ ↦ rfl

lemma isometry_unfold : Isometry (unfold (J := J) (β := β)) :=
  Isometry.of_dist_eq fun ω η ↦ by rw [dist_eq, fold_unfold, fold_unfold]

lemma dist_le_one (ξ η : TwoSidedSym J β) : dist ξ η ≤ 1 :=
  OneSidedSym.dist_le_one (fold ξ) (fold η)

lemma dist_le_pow_iff (ξ η : TwoSidedSym J β) (N : ℕ) :
    dist ξ η ≤ β.1 ^ N ↔
      ∀ k < N, ξ.seq k = η.seq k ∧ ξ.seq (-(k : ℤ) - 1) = η.seq (-(k : ℤ) - 1) := by
  rw [dist_eq, OneSidedSym.dist_le_pow_iff]; simp only [fold, Prod.mk.injEq]

lemma seq_eq_of_dist_lt {ξ η : TwoSidedSym J β} {N : ℕ} (h : dist ξ η < β.1 ^ N) :
    ∀ k ≤ N, ξ.seq k = η.seq k ∧ ξ.seq (-(k : ℤ) - 1) = η.seq (-(k : ℤ) - 1) := fun k hk ↦
  Prod.mk.inj (OneSidedSym.seq_eq_of_dist_lt h k hk)

/-- Completeness of `TwoSidedSym J β`, inherited via the isometry `foldEquiv`. -/
instance instCompleteSpace : CompleteSpace (TwoSidedSym J β) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hc : CauchySeq (fold ∘ u) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε; exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  obtain ⟨ω, hω⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨unfold ω, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω ε hε
  exact ⟨N, fun n hn ↦ by simpa [dist_eq, fold_unfold] using hN n hn⟩

/-- Separability of `TwoSidedSym J β` for countable alphabet `J`. -/
instance instSeparableSpace [Countable J] : TopologicalSpace.SeparableSpace (TwoSidedSym J β) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (OneSidedSym (J × J) β)
  refine ⟨⟨unfold '' D, hDc.image _, Metric.dense_iff.mpr fun ξ r hr ↦ ?_⟩⟩
  obtain ⟨ω, hωd, hωD⟩ := Metric.dense_iff.mp hDd (fold ξ) r hr
  exact ⟨unfold ω, by simpa [Metric.mem_ball, dist_eq, fold_unfold] using hωd, ⟨ω, hωD, rfl⟩⟩

/-- Product σ-algebra on `TwoSidedSym J β`, pulled back along `TwoSidedSym.seq`. -/
instance instMeasurableSpace [MeasurableSpace J] : MeasurableSpace (TwoSidedSym J β) :=
  MeasurableSpace.comap TwoSidedSym.seq MeasurableSpace.pi

lemma measurable_seq [MeasurableSpace J] : Measurable (TwoSidedSym.seq (J := J) (β := β)) :=
  comap_measurable TwoSidedSym.seq

lemma measurable_mk [MeasurableSpace J] : Measurable (TwoSidedSym.mk (J := J) (β := β)) :=
  measurable_iff_comap_le.mpr (by
    rw [instMeasurableSpace, MeasurableSpace.comap_comp]
    change MeasurableSpace.comap id MeasurableSpace.pi ≤ MeasurableSpace.pi
    rw [MeasurableSpace.comap_id])

lemma measurable_eval [MeasurableSpace J] (z : ℤ) :
    Measurable fun ξ : TwoSidedSym J β ↦ ξ.seq z := (measurable_pi_apply z).comp measurable_seq

/-- Measurable equivalence `TwoSidedSym J β ≃ᵐ OneSidedSym (J × J) β`. -/
def foldMeasEquiv [MeasurableSpace J] : TwoSidedSym J β ≃ᵐ OneSidedSym (J × J) β where
  toEquiv := foldEquiv
  measurable_toFun := OneSidedSym.measurable_mk.comp (Measurable.of_eval fun k ↦
    (measurable_eval (k : ℤ)).prodMk (measurable_eval (-(k : ℤ) - 1)))
  measurable_invFun := measurable_mk.comp (Measurable.of_eval fun z ↦ by
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte]; exact measurable_fst.comp (OneSidedSym.measurable_eval z.toNat)
    · simp only [hz, ↓reduceIte]
      exact measurable_snd.comp (OneSidedSym.measurable_eval (-z - 1).toNat))

/-- For any countable discrete alphabet `J`, the product σ-algebra on `TwoSidedSym J β` coincides
with the Borel σ-algebra of its symbolic ultrametric. -/
instance instBorelSpace [Countable J] [MeasurableSpace J] [DiscreteMeasurableSpace J] :
    BorelSpace (TwoSidedSym J β) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · have h1 : @Measurable (TwoSidedSym J β) (OneSidedSym (J × J) β)
        (borel (TwoSidedSym J β)) (borel (OneSidedSym (J × J) β)) fold :=
      isometry_fold.continuous.borel_measurable
    have h3 : (TwoSidedSym.instMeasurableSpace (J := J) (β := β)) =
        MeasurableSpace.comap fold (OneSidedSym.instMeasurableSpace (J := J × J) (β := β)) :=
      le_antisymm (fun s hs ↦ ⟨unfold ⁻¹' s, foldMeasEquiv.symm.measurable hs,
        by ext ξ; simp [unfold_fold]⟩) foldMeasEquiv.measurable.comap_le
    change TwoSidedSym.instMeasurableSpace ≤ borel (TwoSidedSym J β)
    rw [h3, BorelSpace.measurable_eq (α := OneSidedSym (J × J) β)]; exact h1.comap_le
  · refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    have hpre : fold ⁻¹' (unfold (J := J) (β := β) ⁻¹' U) = U := by ext ξ; simp [unfold_fold]
    exact hpre ▸ foldMeasEquiv.measurable
      (isometry_unfold.continuous.isOpen_preimage U hU).measurableSet

lemma measurable_shift [MeasurableSpace J] : Measurable (shift (J := J) (β := β)) :=
  measurable_mk.comp (Measurable.of_eval fun k ↦ measurable_eval (k + 1))

lemma measurable_proj [MeasurableSpace J] : Measurable (proj (J := J) (β := β)) :=
  OneSidedSym.measurable_mk.comp (Measurable.of_eval fun k ↦ measurable_eval (k : ℤ))

lemma dist_shift_iterate_stable_le {ξ ζ : TwoSidedSym J β} (hws : ζ ∈ ws ξ) (n : ℕ) :
    dist (shift^[n] ζ) (shift^[n] ξ) ≤ β.1 ^ n :=
  (dist_le_pow_iff _ _ n).mpr fun k hk ↦ by
    simp only [shift_iterate_seq]
    refine ⟨by simpa [Nat.cast_add] using hws (k + n), ?_⟩
    rw [show -(k : ℤ) - 1 + (n : ℤ) = ((n - k - 1 : ℕ) : ℤ) by omega]; exact hws (n - k - 1)

lemma dist_shift_iterate_unstable_le {ξ ζ : TwoSidedSym J β} (hwu : ζ ∈ wu ξ) (n k : ℕ)
    (hsep : ((n + k : ℕ) : ℕ∞) ≤
      separationTime OneSidedSym.shift OneSidedSym.cyl (proj ξ) (proj ζ)) :
    dist (shift^[n] ζ) (shift^[n] ξ) ≤ β.1 ^ k := by
  have hagree : ∀ m < n + k, ξ.seq m = ζ.seq m := fun m hm ↦
    (OneSidedSym.natCast_le_separationTime_cyl_iff (proj ξ) (proj ζ) (n + k)).mp hsep m hm
  refine (dist_le_pow_iff _ _ k).mpr fun m hm ↦ ?_; simp only [shift_iterate_seq]
  refine ⟨by simpa [Nat.cast_add] using (hagree (m + n) (by omega)).symm, ?_⟩
  by_cases hsign : 0 ≤ -(m : ℤ) - 1 + (n : ℤ)
  · rw [show -(m : ℤ) - 1 + (n : ℤ) = ((n - m - 1 : ℕ) : ℤ) by omega]
    exact (hagree (n - m - 1) (by omega)).symm
  · rw [show -(m : ℤ) - 1 + (n : ℤ) = -(((m - n : ℕ) : ℤ)) - 1 by omega]; exact hwu (m - n)

end TwoSidedSym

/-- Canonical two-sided i.i.d. product probability measure on `TwoSidedSym J β`. -/
noncomputable def twoSidedProdMeasure {J : Type*} [MeasurableSpace J]
    {β : Set.Ioo (0 : ℝ) 1} (w : J → ℝ) : Measure (TwoSidedSym J β) :=
  (Measure.infinitePi (fun _ : ℤ ↦ discreteProbMeasure w)).map TwoSidedSym.mk

lemma twoSidedProdMeasure_def {J : Type*} [MeasurableSpace J]
    {β : Set.Ioo (0 : ℝ) 1} (w : J → ℝ) : twoSidedProdMeasure (β := β) w =
      (Measure.infinitePi (fun _ : ℤ ↦ discreteProbMeasure w)).map TwoSidedSym.mk := rfl

lemma isProbabilityMeasure_twoSidedProdMeasure {J : Type*} [MeasurableSpace J]
    [DiscreteMeasurableSpace J] {β : Set.Ioo (0 : ℝ) 1} {w : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hsum : HasSum w 1) :
    IsProbabilityMeasure (twoSidedProdMeasure (β := β) w) := by
  have := isProbabilityMeasure_discreteProbMeasure hw hsum
  exact ⟨by rw [twoSidedProdMeasure_def, Measure.map_apply TwoSidedSym.measurable_mk
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

lemma measurePreserving_twoSidedShift {J : Type*} [MeasurableSpace J] [DiscreteMeasurableSpace J]
    {β : Set.Ioo (0 : ℝ) 1} {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (hsum : HasSum w 1) :
    MeasurePreserving (TwoSidedSym.shift (J := J) (β := β))
      (twoSidedProdMeasure w) (twoSidedProdMeasure w) := by
  have := isProbabilityMeasure_discreteProbMeasure hw hsum
  refine ⟨TwoSidedSym.measurable_shift, ?_⟩
  rw [twoSidedProdMeasure_def,
    Measure.map_map TwoSidedSym.measurable_shift TwoSidedSym.measurable_mk,
    show TwoSidedSym.shift (J := J) (β := β) ∘ TwoSidedSym.mk =
      TwoSidedSym.mk ∘ (fun ξ : ℤ → J ↦ fun k ↦ ξ (k + 1)) from rfl,
    ← Measure.map_map TwoSidedSym.measurable_mk (Measurable.of_eval fun k ↦
      measurable_pi_apply (k + 1)),
    Measure.map_infinitePi_infinitePi_of_inj (f := fun k : ℤ ↦ k + 1) (add_left_injective 1)]

lemma map_twoSidedProj_prodMeasure {J : Type*} [MeasurableSpace J] [DiscreteMeasurableSpace J]
    {β : Set.Ioo (0 : ℝ) 1} {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (hsum : HasSum w 1) :
    (twoSidedProdMeasure (β := β) w).map TwoSidedSym.proj = oneSidedProdMeasure w := by
  have := isProbabilityMeasure_discreteProbMeasure hw hsum
  rw [twoSidedProdMeasure_def, oneSidedProdMeasure_def,
    Measure.map_map TwoSidedSym.measurable_proj TwoSidedSym.measurable_mk,
    show TwoSidedSym.proj (J := J) (β := β) ∘ TwoSidedSym.mk =
      OneSidedSym.mk ∘ (fun ξ : ℤ → J ↦ fun k : ℕ ↦ ξ k) from rfl,
    ← Measure.map_map OneSidedSym.measurable_mk (Measurable.of_eval fun k ↦
      measurable_pi_apply (k : ℤ)),
    Measure.map_infinitePi_infinitePi_of_inj (f := fun k : ℕ ↦ (k : ℤ)) Nat.cast_injective]

private lemma infinite_leaf_of_nontrivial {J : Type*} [Nontrivial J] {β : Set.Ioo (0 : ℝ) 1}
    (ξ : TwoSidedSym J β) (idx : ℕ → ℤ) (hidx : Function.Injective idx)
    {L : Set (TwoSidedSym J β)}
    (hmem : ∀ n : ℕ, ∀ (a b : J), ∀ [DecidableEq J],
      (⟨fun k : ℤ ↦ if k = idx n then (if ξ.seq k = a then b else a) else ξ.seq k⟩ :
        TwoSidedSym J β) ∈ L) : L.Infinite := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne J
  let flip : ℕ → TwoSidedSym J β := fun n ↦
    ⟨fun k : ℤ ↦ if k = idx n then (if ξ.seq k = a then b else a) else ξ.seq k⟩
  have hinj : Function.Injective flip := fun m n hmn ↦ by
    by_contra hne
    have hval := congrArg (fun x ↦ x.seq (idx m)) hmn
    simp only [flip, ↓reduceIte, hidx.ne hne] at hval
    split_ifs at hval with h1 <;> [exact hab.symm (hval.trans h1); exact h1 hval.symm]
  exact (Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.mpr fun n ↦ hmem n a b)

/-- Every stable leaf `TwoSidedSym.ws ξ` is infinite whenever `Nontrivial J`. -/
theorem infinite_ws_twoSidedSym {J : Type*} [Nontrivial J] {β : Set.Ioo (0 : ℝ) 1}
    (ξ : TwoSidedSym J β) : (TwoSidedSym.ws ξ).Infinite :=
  infinite_leaf_of_nontrivial ξ (fun n ↦ -(n : ℤ) - 1)
    (fun m n h ↦ by dsimp only at h; omega) fun n _ _ _ k ↦ by
    dsimp only; rw [ite_eq_right]; intro h; omega

/-- Every unstable leaf `TwoSidedSym.wu ξ` is infinite whenever `Nontrivial J`. -/
theorem infinite_wu_twoSidedSym {J : Type*} [Nontrivial J] {β : Set.Ioo (0 : ℝ) 1}
    (ξ : TwoSidedSym J β) : (TwoSidedSym.wu ξ).Infinite :=
  infinite_leaf_of_nontrivial ξ (fun n ↦ (n : ℤ)) Nat.cast_injective fun n _ _ _ k ↦ by
    dsimp only; rw [ite_eq_right]; intro h; omega

/-- Piece-constant roof function `ξ ↦ Rj (ξ.seq 0)` on `TwoSidedSym J β`. -/
abbrev symbolicRoof {J : Type*} {β : Set.Ioo (0 : ℝ) 1} (Rj : J → ℕ) (ξ : TwoSidedSym J β) : ℕ :=
  Rj (ξ.seq 0)

/-- Ambient skyscraper space over `TwoSidedSym J β` with roof `symbolicRoof Rj`, wrapped so it
carries the canonical level-wise metric `towerSymbolicDist` without `YoungTower` instance clashes.
-/
@[ext]
structure SymbolicTower {J : Type*} {β : Set.Ioo (0 : ℝ) 1} (Rj : J → ℕ) where
  /-- Underlying point in `YoungTower (symbolicRoof Rj)`. -/
  toTower : YoungTower (symbolicRoof (β := β) Rj)

namespace SymbolicTower

variable {J : Type*} {β : Set.Ioo (0 : ℝ) 1} {Rj : J → ℕ}

/-- Level-wise metric space instance on `SymbolicTower Rj`. -/
noncomputable instance instMetricSpace : MetricSpace (SymbolicTower (β := β) Rj) where
  dist p q := towerSymbolicDist (symbolicRoof Rj) p.toTower q.toTower
  dist_self p := towerSymbolicDist_self (symbolicRoof Rj) p.toTower
  dist_comm p q := towerSymbolicDist_symm (symbolicRoof Rj) p.toTower q.toTower
  dist_triangle p q r := towerSymbolicDist_triangle (symbolicRoof Rj) p.toTower q.toTower r.toTower
  eq_of_dist_eq_zero h := SymbolicTower.ext (towerSymbolicDist_eq_zero.mp h)

lemma dist_eq (p q : SymbolicTower (β := β) Rj) :
    dist p q = towerSymbolicDist (symbolicRoof Rj) p.toTower q.toTower := rfl

lemma dist_eq_if (p q : SymbolicTower (β := β) Rj) :
    dist p q = if p.toTower.level = q.toTower.level then
      dist p.toTower.baseProj q.toTower.baseProj else 1 :=
  towerSymbolicDist_eq_dist_of_le_one TwoSidedSym.dist_le_one p.toTower q.toTower

lemma dist_le_one (p q : SymbolicTower (β := β) Rj) : dist p q ≤ 1 :=
  towerSymbolicDist_le_one (symbolicRoof Rj) p.toTower q.toTower

/-- Completeness of `SymbolicTower Rj`. -/
instance instCompleteSpace : CompleteSpace (SymbolicTower (β := β) Rj) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
  have hlv : ∀ m ≥ N₀, (u m).toTower.level = (u N₀).toTower.level := fun m hm ↦ by
    have hlt := hN₀ m hm N₀ le_rfl
    by_contra hne; rw [dist_eq_if, ite_eq_right_of_eq_false _ _ (eq_false hne)] at hlt; linarith
  have hbase_cauchy : CauchySeq fun m ↦ (u (m + N₀)).toTower.baseProj :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu (min (1 / 2) ε) (lt_min (by norm_num) hε)
      refine ⟨N₁, fun m hm n hn ↦ ?_⟩
      have hlt := hN₁ (m + N₀) (by omega) (n + N₀) (by omega)
      rw [dist_eq_if, ite_eq_left_of_eq_true _ _ (eq_true ((hlv (m + N₀) (by omega)).trans
        (hlv (n + N₀) (by omega)).symm))] at hlt
      exact hlt.trans_le (min_le_right _ _)
  obtain ⟨ξ, hξ⟩ := cauchySeq_tendsto_of_complete hbase_cauchy
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hξ (β.1 ^ 0) (pow_pos β.2.1 0)
  have hseq0 : (u (N₁ + N₀)).toTower.baseProj.seq 0 = ξ.seq 0 :=
    (TwoSidedSym.seq_eq_of_dist_lt (hN₁ N₁ le_rfl) 0 le_rfl).1
  have hlt_lim : (u N₀).toTower.level < symbolicRoof Rj ξ := by
    have h1 := (u (N₁ + N₀)).toTower.level_lt
    rw [hlv (N₁ + N₀) (by omega)] at h1; simpa [symbolicRoof, hseq0] using h1
  let lim : SymbolicTower (β := β) Rj := ⟨⟨ξ, (u N₀).toTower.level, hlt_lim⟩⟩
  refine ⟨lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hξ ε hε
  refine ⟨N₂ + N₀, fun m hm ↦ ?_⟩
  have hlv_m : (u m).toTower.level = lim.toTower.level := hlv m (by omega)
  rw [dist_eq_if, ite_eq_left_of_eq_true _ _ (eq_true hlv_m)]
  simpa [lim, Nat.sub_add_cancel (show N₀ ≤ m by omega)] using hN₂ (m - N₀) (by omega)

/-- Separability of `SymbolicTower Rj` for countable `J`. -/
instance instSeparableSpace [Countable J] :
    TopologicalSpace.SeparableSpace (SymbolicTower (β := β) Rj) := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (TwoSidedSym J β)
  let S : Set (SymbolicTower (β := β) Rj) := { p | p.toTower.baseProj ∈ D }
  have hSc : S.Countable := by
    let emb : S → D × ℕ := fun p ↦ (⟨p.1.toTower.baseProj, p.2⟩, p.1.toTower.level)
    have hinj : Function.Injective emb := fun p q h ↦
      Subtype.ext (SymbolicTower.ext (YoungTower.ext (congrArg (fun x : D × ℕ ↦ x.1.1) h)
        (congrArg (fun x : D × ℕ ↦ x.2) h)))
    have := hDc.to_subtype; have := hinj.countable; exact Set.countable_coe_iff.mp this
  refine ⟨⟨S, hSc, Metric.dense_iff.mpr fun p r hr ↦ ?_⟩⟩
  obtain ⟨η, hηd, hηD⟩ := Metric.dense_iff.mp hDd p.toTower.baseProj (min r (β.1 ^ 0))
    (lt_min hr (pow_pos β.2.1 0))
  have hseq0 : η.seq 0 = p.toTower.baseProj.seq 0 :=
    (TwoSidedSym.seq_eq_of_dist_lt ((Metric.mem_ball.mp hηd).trans_le (min_le_right _ _)) 0
      le_rfl).1
  have hlt : p.toTower.level < symbolicRoof Rj η := by
    have := p.toTower.level_lt; simp [symbolicRoof, hseq0]
  refine ⟨⟨⟨η, p.toTower.level, hlt⟩⟩, ?_, hηD⟩
  rw [Metric.mem_ball, dist_eq_if]
  simp only [↓reduceIte]
  exact (Metric.mem_ball.mp hηd).trans_le (min_le_left _ _)

/-- Measurable space instance on `SymbolicTower Rj`, pulled back from `YoungTower`. -/
instance instMeasurableSpace [MeasurableSpace J] :
    MeasurableSpace (SymbolicTower (β := β) Rj) :=
  MeasurableSpace.comap SymbolicTower.toTower inferInstance

lemma measurable_toTower [MeasurableSpace J] :
    Measurable (SymbolicTower.toTower (J := J) (β := β) (Rj := Rj)) :=
  comap_measurable SymbolicTower.toTower

lemma measurable_mk [MeasurableSpace J] :
    Measurable (SymbolicTower.mk (J := J) (β := β) (Rj := Rj)) :=
  measurable_iff_comap_le.mpr (by
    rw [instMeasurableSpace, MeasurableSpace.comap_comp]
    change MeasurableSpace.comap id _ ≤ _; rw [MeasurableSpace.comap_id])

/-- Borel space instance on `SymbolicTower Rj` for countable discrete `J`. -/
instance instBorelSpace [Countable J] [MeasurableSpace J] [DiscreteMeasurableSpace J] :
    BorelSpace (SymbolicTower (β := β) Rj) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · have hcont_lv : Continuous fun p : SymbolicTower (β := β) Rj ↦ p.toTower.level :=
      continuous_discrete_rng.mpr fun k ↦ Metric.isOpen_iff.mpr fun p hp ↦
        ⟨1 / 2, by norm_num, fun q hq ↦ by
          by_contra hne
          have hne' : q.toTower.level ≠ p.toTower.level := fun h ↦ hne (h.trans hp)
          have hlt := Metric.mem_ball.mp hq
          rw [dist_eq_if, ite_eq_right_of_eq_false _ _ (eq_false hne')] at hlt; linarith⟩
    have hcont_bp : Continuous fun p : SymbolicTower (β := β) Rj ↦ p.toTower.baseProj :=
      Metric.continuous_iff.mpr fun p ε hε ↦ ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun q hq ↦ by
        have hlv : q.toTower.level = p.toTower.level := by
          by_contra hne; have h1 := hq.trans_le (min_le_left _ _)
          rw [dist_eq_if, ite_eq_right_of_eq_false _ _ (eq_false hne)] at h1; linarith
        have hd := hq.trans_le (min_le_right _ _)
        rwa [dist_eq_if, ite_eq_left_of_eq_true _ _ (eq_true hlv)] at hd⟩
    exact ((@YoungTower.measurable_iff _ _ _ (borel (SymbolicTower (β := β) Rj)) _ _).mpr
      ⟨hcont_bp.borel_measurable.mono le_rfl (le_of_eq BorelSpace.measurable_eq),
       hcont_lv.borel_measurable.mono le_rfl (le_of_eq BorelSpace.measurable_eq)⟩).comap_le
  · refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    rw [show U = ⋃ k : ℕ, { p : SymbolicTower (β := β) Rj | p.toTower.level = k } ∩ U by ext; simp]
    refine MeasurableSet.iUnion fun k ↦ ?_
    let Vk : Set (TwoSidedSym J β) :=
      { ξ | ∃ hlt : k < symbolicRoof Rj ξ, (⟨⟨ξ, k, hlt⟩⟩ : SymbolicTower (β := β) Rj) ∈ U }
    have hVk_open : IsOpen Vk := Metric.isOpen_iff.mpr fun ξ ⟨hlt, hξU⟩ ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (⟨⟨ξ, k, hlt⟩⟩ : SymbolicTower (β := β) Rj)
        hξU
      refine ⟨min ε (β.1 ^ 0), lt_min hε (pow_pos β.2.1 0), fun η hη ↦ ?_⟩
      have hseq0 : η.seq 0 = ξ.seq 0 :=
        (TwoSidedSym.seq_eq_of_dist_lt ((Metric.mem_ball.mp hη).trans_le (min_le_right _ _)) 0
          le_rfl).1
      refine ⟨by simpa [symbolicRoof, hseq0] using hlt, hball (Metric.mem_ball.mpr ?_)⟩
      rw [dist_eq_if]; simp only [↓reduceIte]
      exact (Metric.mem_ball.mp hη).trans_le (min_le_left _ _)
    have hslice : { p : SymbolicTower (β := β) Rj | p.toTower.level = k } ∩ U =
        { p : SymbolicTower (β := β) Rj | p.toTower.level = k } ∩
          (fun p : SymbolicTower (β := β) Rj ↦ p.toTower.baseProj) ⁻¹' Vk := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Vk]
      refine ⟨fun ⟨hk, hpU⟩ ↦ ⟨hk, hk ▸ p.toTower.level_lt, ?_⟩, fun ⟨hk, hlt, hpU⟩ ↦ ⟨hk, ?_⟩⟩
      · rwa [show (⟨⟨p.toTower.baseProj, k, hk ▸ p.toTower.level_lt⟩⟩ :
            SymbolicTower (β := β) Rj) = p from SymbolicTower.ext (YoungTower.ext rfl hk.symm)]
      · rwa [show (⟨⟨p.toTower.baseProj, k, hlt⟩⟩ : SymbolicTower (β := β) Rj) = p from
            SymbolicTower.ext (YoungTower.ext rfl hk.symm)] at hpU
    rw [hslice]
    exact ((YoungTower.measurable_level.comp measurable_toTower) (measurableSet_singleton k)).inter
      ((YoungTower.measurable_baseProj.comp measurable_toTower) hVk_open.measurableSet)

/-- Tower dynamics on `SymbolicTower Rj`. -/
def towerMap (hR : ∀ j, 1 ≤ Rj j) (p : SymbolicTower (β := β) Rj) : SymbolicTower (β := β) Rj :=
  ⟨YoungTower.map TwoSidedSym.shift (fun ξ ↦ hR (ξ.seq 0)) p.toTower⟩

/-- Base slice `{ p | p.toTower.level = 0 } ⊆ SymbolicTower Rj`. -/
def baseSlice (Rj : J → ℕ) : Set (SymbolicTower (β := β) Rj) := { p | p.toTower.level = 0 }

/-- Base inclusion `TwoSidedSym J β → SymbolicTower.baseSlice Rj`. -/
def baseEmb (hR : ∀ j, 1 ≤ Rj j) (ξ : TwoSidedSym J β) : baseSlice (β := β) Rj :=
  ⟨⟨YoungTower.baseIncl (R := symbolicRoof Rj) (fun η ↦ hR (η.seq 0)) ξ⟩, rfl⟩

/-- Canonical base equivalence `baseSlice Rj ≃ᵐ TwoSidedSym J β`. -/
def baseMeasEquiv [MeasurableSpace J] (hR : ∀ j, 1 ≤ Rj j) :
    baseSlice (β := β) Rj ≃ᵐ TwoSidedSym J β where
  toFun x := x.1.toTower.baseProj; invFun := baseEmb hR
  left_inv x := Subtype.ext (SymbolicTower.ext (YoungTower.ext rfl x.2.symm))
  right_inv _ := rfl
  measurable_toFun :=
    (YoungTower.measurable_baseProj.comp measurable_toTower).comp measurable_subtype_coe
  measurable_invFun := Measurable.subtype_mk
    (measurable_mk.comp (YoungTower.measurable_baseIncl fun (η : TwoSidedSym J β) ↦ hR (η.seq 0)))

end SymbolicTower

lemma measurable_twoSidedRoof {J : Type*} [MeasurableSpace J] [DiscreteMeasurableSpace J]
    {β : Set.Ioo (0 : ℝ) 1} (Rj : J → ℕ) : Measurable (symbolicRoof (β := β) Rj) :=
  (measurable_of_discrete' Rj).comp (TwoSidedSym.measurable_eval 0)

lemma integrable_twoSidedRoof {J : Type*} [MeasurableSpace J] [DiscreteMeasurableSpace J]
    {β : Set.Ioo (0 : ℝ) 1} {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (hsum : HasSum w 1)
    {Rj : J → ℕ} (hRsum : Summable fun j : J ↦ w j * (Rj j : ℝ)) :
    Integrable (fun ξ : TwoSidedSym J β ↦ (symbolicRoof Rj ξ : ℝ)) (twoSidedProdMeasure w) := by
  have : IsProbabilityMeasure (discreteProbMeasure w) :=
    isProbabilityMeasure_discreteProbMeasure hw hsum
  have hmp0 : MeasurePreserving (fun ξ : TwoSidedSym J β ↦ ξ.seq 0)
      (twoSidedProdMeasure w) (discreteProbMeasure w) :=
    ⟨TwoSidedSym.measurable_eval 0, by
      rw [twoSidedProdMeasure_def, Measure.map_map (TwoSidedSym.measurable_eval 0)
        TwoSidedSym.measurable_mk]
      exact Measure.infinitePi_map_eval _ (0 : ℤ)⟩
  have hIntJ : Integrable (fun j : J ↦ (Rj j : ℝ)) (discreteProbMeasure w) :=
    integrable_discreteProbMeasure hw
      (by simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hRsum)
  exact hmp0.integrable_comp_of_integrable hIntJ

/-- **Two-sided countable symbolic-product hyperbolic Young tower**:
for any countable nonempty discrete alphabet `J`, `β ∈ (0, 1)`, strictly positive weights `w`
summing to `1`, and roof heights `Rj : J → ℕ` with `Rj ≥ 1`, `gcd {Rj} = 1`, and
`∑' j, w j * Rj j < ∞`, `SymbolicTower Rj` carries a complete separable bounded hyperbolic Young
tower structure with `K = 1` over the one-sided full-branch Gibbs–Markov shift. -/
theorem isHyperbolicYoungTower_symbolicTower {J : Type*} [Countable J] [Nonempty J]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (β : Set.Ioo (0 : ℝ) 1) {w : J → ℝ} (hw : ∀ j, 0 < w j) (hsum : HasSum w 1)
    {Rj : J → ℕ} (hR : ∀ j, 1 ≤ Rj j) (hgcd : ∀ d : ℕ, (∀ j, d ∣ Rj j) → d = 1)
    (hRsum : Summable fun j : J ↦ w j * (Rj j : ℝ)) :
    let e := SymbolicTower.baseMeasEquiv (β := β) hR
    IsHyperbolicYoungTower (SymbolicTower.towerMap (β := β) hR)
      (SymbolicTower.baseSlice (β := β) Rj) (fun x ↦ e ⁻¹' TwoSidedSym.ws (e x))
      (fun x ↦ e ⁻¹' TwoSidedSym.wu (e x)) (fun x ↦ symbolicRoof Rj (e x))
      (fun x ↦ e.symm (TwoSidedSym.shift (e x))) ((twoSidedProdMeasure (β := β) w).map e.symm)
      (fun x ↦ TwoSidedSym.proj (e x)) (OneSidedSym.shift (J := J) (β := β))
      (oneSidedProdMeasure (β := β) w) (oneSidedProdMeasure (β := β) w)
      (OneSidedSym.cyl (J := J) (β := β)) β.1 1 := by
  intro e
  have : IsProbabilityMeasure (twoSidedProdMeasure (β := β) w) :=
    isProbabilityMeasure_twoSidedProdMeasure (fun j ↦ (hw j).le) hsum
  have hRm := measurable_twoSidedRoof (β := β) Rj
  have hmp_e_symm : MeasurePreserving e.symm (twoSidedProdMeasure (β := β) w)
      ((twoSidedProdMeasure (β := β) w).map e.symm) := ⟨e.symm.measurable, rfl⟩
  have hmp_e : MeasurePreserving e ((twoSidedProdMeasure (β := β) w).map e.symm)
      (twoSidedProdMeasure (β := β) w) :=
    ⟨e.measurable, by rw [Measure.map_map e.measurable e.symm.measurable]; simp⟩
  have hiter_f : ∀ (n : ℕ) (x : SymbolicTower.baseSlice (β := β) Rj),
      e ((fun y ↦ e.symm (TwoSidedSym.shift (e y)))^[n] x) =
        TwoSidedSym.shift^[n] (e x) := by
    intro n x; induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, ih, e.apply_symm_apply, Function.iterate_succ_apply]
  have he_apply : ∀ u : SymbolicTower.baseSlice (β := β) Rj, e u = u.1.toTower.baseProj :=
    fun _ ↦ rfl
  have hdist_base : ∀ (x z : SymbolicTower.baseSlice (β := β) Rj),
      dist (x : SymbolicTower (β := β) Rj) (z : SymbolicTower (β := β) Rj) = dist (e x) (e z) :=
    fun x z ↦ by
      rw [SymbolicTower.dist_eq_if, ite_eq_left_of_eq_true _ _ (eq_true (x.2.trans z.2.symm)),
        he_apply, he_apply]
  have hiter_T : ∀ (p : SymbolicTower (β := β) Rj) (k : ℕ),
      (SymbolicTower.towerMap (β := β) hR)^[k] p =
        ⟨(YoungTower.map TwoSidedSym.shift (fun ξ ↦ hR (ξ.seq 0)))^[k] p.toTower⟩ := fun p k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      rfl
  have hbase_u : ∀ u : SymbolicTower.baseSlice (β := β) Rj,
      u.1.toTower = YoungTower.baseIncl (R := symbolicRoof Rj) (fun ξ ↦ hR (ξ.seq 0)) (e u) :=
    fun u ↦ YoungTower.ext (he_apply u).symm u.2
  have hdist_ne_roof : ∀ {x z : SymbolicTower.baseSlice (β := β) Rj},
      symbolicRoof Rj (e x) ≠ symbolicRoof Rj (e z) →
        dist (x : SymbolicTower (β := β) Rj) (z : SymbolicTower (β := β) Rj) = 1 := by
    intro x z hneq; rw [hdist_base, TwoSidedSym.dist_eq]
    have hsep0 : separationTime OneSidedSym.shift OneSidedSym.cyl
        (TwoSidedSym.fold (e x)) (TwoSidedSym.fold (e z)) = (0 : ℕ) :=
      le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨0, rfl, by
        simpa [OneSidedSym.samePartitionPiece_cyl_iff] using
          fun h ↦ hneq (congrArg Rj (congrArg Prod.fst h))⟩) bot_le
    rw [OneSidedSym.dist_eq, symbolicDist_def, hsep0]; exact pow_zero β.1
  refine
    { measurable_T := SymbolicTower.measurable_mk.comp
        ((YoungTower.measurable_map TwoSidedSym.measurable_shift hRm (fun ξ ↦ hR (ξ.seq 0))).comp
          SymbolicTower.measurable_toTower)
      nonempty_base := by
        rcases ‹Nonempty J› with ⟨j₀⟩; exact ⟨(e.symm ⟨fun _ ↦ j₀⟩).1, (e.symm _).2⟩
      measurableSet_base := (YoungTower.measurable_level.comp SymbolicTower.measurable_toTower)
          (measurableSet_singleton 0)
      ws_refl := fun _ _ ↦ rfl, ws_symm := fun h k ↦ (h k).symm
      ws_trans := fun h1 h2 k ↦ (h2 k).trans (h1 k)
      wu_refl := fun _ _ ↦ rfl, wu_symm := fun h k ↦ (h k).symm
      wu_trans := fun h1 h2 k ↦ (h2 k).trans (h1 k)
      product_structure := fun x y ↦ by
        rcases TwoSidedSym.product_structure (e x) (e y) with ⟨ζ, hζ, huniq⟩
        exact ⟨e.symm ζ, by simpa using hζ, fun z hz ↦ e.injective (by simpa using huniq (e z) hz)⟩
      gibbsMarkov := isFullBranchGibbsMarkov_oneSidedSym β hw hsum
      measurable_πbar := TwoSidedSym.measurable_proj.comp e.measurable
      surjective_πbar := TwoSidedSym.surjective_proj.comp e.surjective
      πbar_eq_iff := fun x y ↦ TwoSidedSym.proj_eq_iff (e x) (e y)
      semiconj_πbar := fun x ↦ by simp [TwoSidedSym.semiconj_proj (e x)]
      measurable_R := hRm.comp e.measurable, one_le_R := fun x ↦ hR ((e x).seq 0)
      f_eq_iterate := fun x ↦ by
        rw [hiter_T (x : SymbolicTower (β := β) Rj) (symbolicRoof Rj (e x)),
          hbase_u, YoungTower.map_iterate_return]; rfl
      integrable_R := hmp_e.integrable_comp_of_integrable
        (integrable_twoSidedRoof (fun j ↦ (hw j).le) hsum hRsum)
      isProbabilityMeasure_ν :=
        ⟨by rw [Measure.map_apply e.symm.measurable MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
      measurePreserving_f :=
        (hmp_e_symm.comp (measurePreserving_twoSidedShift (β := β) (fun j ↦ (hw j).le) hsum)).comp
          hmp_e
      map_πbar_ν := by
        change ((twoSidedProdMeasure (β := β) w).map e.symm).map (TwoSidedSym.proj ∘ e) = _
        rw [← Measure.map_map TwoSidedSym.measurable_proj e.measurable, hmp_e.map_eq,
          map_twoSidedProj_prodMeasure (fun j ↦ (hw j).le) hsum]
      exists_piece_return := ⟨Rj, hR, hgcd, fun j x hx ↦ by
        change Rj ((e x).seq 0) = Rj j; rw [show (e x).seq 0 = j from hx]⟩
      one_le_K := le_rfl
      stable_contract := fun hws n ↦ by
        rw [hdist_base, hiter_f, hiter_f, one_mul]
        exact TwoSidedSym.dist_shift_iterate_stable_le hws n
      unstable_contract := fun hwu n k hsep ↦ by
        rw [hdist_base, hiter_f, hiter_f, one_mul]
        exact TwoSidedSym.dist_shift_iterate_unstable_le hwu n k hsep
      excursion_lip := fun x z ℓ hℓ ↦ by
        rw [one_mul, hiter_T (x : SymbolicTower (β := β) Rj) ℓ,
          hiter_T (z : SymbolicTower (β := β) Rj) ℓ, hbase_u x, hbase_u z]
        rcases eq_or_lt_of_le (hℓ.trans (min_le_left _ _)) with hxeq | hxlt
        · rcases eq_or_lt_of_le (hℓ.trans (min_le_right _ _)) with hzeq | hzlt
          · rw [show (YoungTower.map TwoSidedSym.shift (fun ξ ↦ hR (ξ.seq 0)))^[ℓ]
                  (YoungTower.baseIncl (fun ξ ↦ hR (ξ.seq 0)) (e x)) =
                  YoungTower.baseIncl (fun ξ ↦ hR (ξ.seq 0)) (TwoSidedSym.shift (e x)) from
                hxeq ▸ YoungTower.map_iterate_return _ _ (e x),
              show (YoungTower.map TwoSidedSym.shift (fun ξ ↦ hR (ξ.seq 0)))^[ℓ]
                  (YoungTower.baseIncl (fun ξ ↦ hR (ξ.seq 0)) (e z)) =
                  YoungTower.baseIncl (fun ξ ↦ hR (ξ.seq 0)) (TwoSidedSym.shift (e z)) from
                hzeq ▸ YoungTower.map_iterate_return _ _ (e z)]
            exact le_add_of_nonneg_left dist_nonneg
          · exact (SymbolicTower.dist_le_one _ _).trans
              (by rw [hdist_ne_roof (by omega)]; exact le_add_of_nonneg_right dist_nonneg)
        · rcases eq_or_lt_of_le (hℓ.trans (min_le_right _ _)) with hzeq | hzlt
          · exact (SymbolicTower.dist_le_one _ _).trans
              (by rw [hdist_ne_roof (by omega)]; exact le_add_of_nonneg_right dist_nonneg)
          · rw [YoungTower.map_iterate_of_lt _ _ hxlt, YoungTower.map_iterate_of_lt _ _ hzlt,
              SymbolicTower.dist_eq_if]
            simp only [↓reduceIte, ← hdist_base]
            exact le_add_of_nonneg_right dist_nonneg }

end TwoSidedShift

end Dynamics

end
