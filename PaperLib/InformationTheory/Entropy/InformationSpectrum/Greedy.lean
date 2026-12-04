module

public import PaperLib.InformationTheory.Entropy.InformationSpectrum.Envelope

/-!
# Greedy Maximal Distributions in Information-Spectrum Lower-Bound Families

Recursive greedy construction `PaperLib.PMF.greedyStep` and `PaperLib.PMF.greedyInfoMaximal` for a
nonempty finite family `P : ∀ i, PMF (S i)` of finitely supported discrete probability
distributions, together with its feasibility in `PaperLib.PMF.infoSpectrumFeasible P`, majorization
optimality over all distributions in `PaperLib.PMF.infoSpectrumFeasible P`, Rényi entropy
minimality across all extended orders $\alpha \in [0, \infty]$, and linear support-cardinality
bound `2 * ∑ i, (P i).support.ncard`.

## Main declarations

- `PaperLib.PMF.greedyStep`, `PaperLib.PMF.greedyFeasibleSet`,
  `PaperLib.PMF.greedyFeasibleSet_def`, `PaperLib.PMF.mem_greedyFeasibleSet`,
  `PaperLib.PMF.greedyStep_eq`, `PaperLib.PMF.greedyStep_eq_of_mem_of_le`,
  `PaperLib.PMF.greedyStep_nonneg`, `PaperLib.PMF.greedyStep_le_one`,
  `PaperLib.PMF.greedyStep_antitone`, `PaperLib.PMF.greedyStep_pos_iff_nonempty`,
  `PaperLib.PMF.greedyStep_mem_feasibleSet`, `PaperLib.PMF.sum_range_greedyStep_le_one`,
  `PaperLib.PMF.min_sInf_one_sub_mem_greedyFeasibleSet`,
  `PaperLib.PMF.greedyStep_pos_of_sum_lt_one`,
  `PaperLib.PMF.sum_range_greedyStep_eq_one_of_eq_zero`,
  `PaperLib.PMF.greedyFeasibleSet_eq_Ioc_one`,
  `PaperLib.PMF.sum_range_succ_greedyStep_eq_envelope_of_notMem`,
  `PaperLib.PMF.subsingleton_greedyStep_Ioo`, `PaperLib.PMF.ncard_greedyStep_eq_val_le`,
  `PaperLib.PMF.ncard_greedyStep_eq_val_le_of_exists_lt`,
  `PaperLib.PMF.greedyStep_eq_zero_of_two_mul_sum_ncard_le`,
  `PaperLib.PMF.sum_range_two_mul_sum_ncard_greedyStep_eq_one`,
  `PaperLib.PMF.tsum_greedyStep_eq_one`.
- `PaperLib.PMF.greedyInfoMaximal`, `PaperLib.PMF.greedyInfoMaximal_apply`,
  `PaperLib.PMF.greedyInfoMaximal_antitone`, `PaperLib.PMF.greedyInfoMaximal_sortedMass`,
  `PaperLib.PMF.greedyInfoMaximal_infoSpectrumLe`, `PaperLib.PMF.majorizedBy_greedyInfoMaximal`,
  `PaperLib.PMF.greedyInfoMaximal_support_ncard_le`,
  `PaperLib.PMF.greedyInfoMaximal_support_card_le`.
- `PaperLib.InformationTheory.pmfRenyiEntropy_greedyInfoMaximal_le`,
  `PaperLib.InformationTheory.pmfRenyiEntropyBits_greedyInfoMaximal_le`.

## References

- Te Sun Han, *Information-Spectrum Methods in Information Theory*, Springer, Berlin, 2003,
  DOI `10.1007/978-3-662-12066-8`.
- Ferdinando Cicalese and Ugo Vaccaro, *Supermodularity and subadditivity properties of the entropy
  on the majorization lattice*, IEEE Trans. Inform. Theory 48 (2002), no. 4, 933–938,
  DOI `10.1109/18.992785`.
- Albert W. Marshall, Ingram Olkin, and Barry C. Arnold, *Inequalities: Theory of Majorization
  and Its Applications*, 2nd ed., Springer, New York, 2010, DOI `10.1007/978-0-387-68276-1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Finset Filter

namespace PaperLib.PMF

/-! ### 1. Recursive Greedy Construction -/

section GreedyInfoMaximal

variable {ι : Type*} {S : ι → Type*}

private def greedyAux [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) : ℕ → ℝ × ℝ
  | 0 =>
    let A : Set ℝ := { u : ℝ | 0 < u ∧ u ≤ 1 ∧ 0 + u ≤ infoSpectrumEnvelope P u }
    have := Classical.propDecidable A.Nonempty
    let x : ℝ := if A.Nonempty then sSup A else 0
    (x, x)
  | k + 1 =>
    let prev := greedyAux P k
    let A : Set ℝ :=
      { u : ℝ | 0 < u ∧ u ≤ prev.1 ∧ prev.2 + u ≤ infoSpectrumEnvelope P u }
    have := Classical.propDecidable A.Nonempty
    let x : ℝ := if A.Nonempty then sSup A else 0
    (x, prev.2 + x)

/-- `k`-th greedy probability mass `greedyStep P k` (0-indexed) constructed recursively from the
upper-tail envelope `PaperLib.PMF.infoSpectrumEnvelope P`. -/
def greedyStep [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) (k : ℕ) : ℝ :=
  (greedyAux P k).1

/-- Feasible threshold set at step `k` of the greedy construction. -/
def greedyFeasibleSet [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) (k : ℕ) : Set ℝ :=
  { u : ℝ | 0 < u ∧
    u ≤ (if k = 0 then 1 else greedyStep P (k - 1)) ∧
    (∑ j ∈ Finset.range k, greedyStep P j) + u ≤ infoSpectrumEnvelope P u }

/-- Definitional unfolding of `PaperLib.PMF.greedyFeasibleSet`. -/
lemma greedyFeasibleSet_def [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) (k : ℕ) :
    greedyFeasibleSet P k =
      { u : ℝ | 0 < u ∧
        u ≤ (if k = 0 then 1 else greedyStep P (k - 1)) ∧
        (∑ j ∈ Finset.range k, greedyStep P j) + u ≤ infoSpectrumEnvelope P u } := by
  unfold greedyFeasibleSet
  rfl

/-- Membership characterization for `PaperLib.PMF.greedyFeasibleSet`. -/
@[simp, grind =]
lemma mem_greedyFeasibleSet [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) (k : ℕ) (u : ℝ) :
    u ∈ greedyFeasibleSet P k ↔
      0 < u ∧
        u ≤ (if k = 0 then 1 else greedyStep P (k - 1)) ∧
        (∑ j ∈ Finset.range k, greedyStep P j) + u ≤ infoSpectrumEnvelope P u := by
  unfold greedyFeasibleSet
  rfl

private lemma greedyAux_snd_eq_sum [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) (k : ℕ) :
    (greedyAux P k).2 = ∑ j ∈ Finset.range (k + 1), greedyStep P j := by
  induction k with
  | zero =>
    change (greedyAux P 0).1 = ∑ j ∈ Finset.range 1, greedyStep P j
    simp [greedyStep]
  | succ k ih =>
    change (greedyAux P k).2 + greedyStep P (k + 1) =
      ∑ j ∈ Finset.range (k + 2), greedyStep P j
    rw [ih, ← Finset.sum_range_succ]

/-- Recursive supremum equation for `PaperLib.PMF.greedyStep P k` for every `k : ℕ`. -/
theorem greedyStep_eq [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) (k : ℕ) :
    have := Classical.propDecidable (greedyFeasibleSet P k).Nonempty
    greedyStep P k =
      if (greedyFeasibleSet P k).Nonempty then sSup (greedyFeasibleSet P k) else 0 := by
  classical
  cases k with
  | zero =>
    have hset : { u : ℝ | 0 < u ∧ u ≤ 1 ∧ 0 + u ≤ infoSpectrumEnvelope P u } =
        greedyFeasibleSet P 0 := by
      ext u; simp [greedyFeasibleSet]
    change (if { u : ℝ | 0 < u ∧ u ≤ 1 ∧ 0 + u ≤ infoSpectrumEnvelope P u }.Nonempty then
        sSup { u : ℝ | 0 < u ∧ u ≤ 1 ∧ 0 + u ≤ infoSpectrumEnvelope P u } else 0) =
      if (greedyFeasibleSet P 0).Nonempty then sSup (greedyFeasibleSet P 0) else 0
    simp only [hset]
  | succ k =>
    have hset : { u : ℝ | 0 < u ∧ u ≤ (greedyAux P k).1 ∧
          (greedyAux P k).2 + u ≤ infoSpectrumEnvelope P u } =
        greedyFeasibleSet P (k + 1) := by
      ext u; simp [greedyFeasibleSet, greedyStep, greedyAux_snd_eq_sum P k]
    change (if { u : ℝ | 0 < u ∧ u ≤ (greedyAux P k).1 ∧
          (greedyAux P k).2 + u ≤ infoSpectrumEnvelope P u }.Nonempty then
        sSup { u : ℝ | 0 < u ∧ u ≤ (greedyAux P k).1 ∧
          (greedyAux P k).2 + u ≤ infoSpectrumEnvelope P u } else 0) =
      if (greedyFeasibleSet P (k + 1)).Nonempty then
        sSup (greedyFeasibleSet P (k + 1)) else 0
    simp only [hset]

/-- Every greedy mass `greedyStep P k` is nonnegative. -/
theorem greedyStep_nonneg [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) (k : ℕ) :
    0 ≤ greedyStep P k := by
  classical
  rw [greedyStep_eq]
  split_ifs with hne
  · exact Real.sSup_nonneg fun _ hu ↦ hu.1.le
  · exact le_rfl

/-- Every greedy mass `greedyStep P k` is at most `1`. -/
theorem greedyStep_le_one [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) (k : ℕ) :
    greedyStep P k ≤ 1 := by
  classical
  induction k with
  | zero =>
    rw [greedyStep_eq]
    split_ifs with hne
    · exact csSup_le hne fun _ hu ↦ by simpa using hu.2.1
    · exact zero_le_one
  | succ k ih =>
    rw [greedyStep_eq]
    split_ifs with hne
    · exact csSup_le hne fun _ hu ↦ (by simpa using hu.2.1 : _ ≤ greedyStep P k).trans ih
    · exact zero_le_one

private lemma bddAbove_greedyFeasibleSet [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (k : ℕ) :
    BddAbove (greedyFeasibleSet P k) :=
  ⟨if k = 0 then 1 else greedyStep P (k - 1), fun _ hu ↦ hu.2.1⟩

/-- Exact characterization of `greedyStep P k` when a member `u ∈ greedyFeasibleSet P k`
upper-bounds every feasible element. -/
theorem greedyStep_eq_of_mem_of_le [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    {k : ℕ} {u : ℝ} (hu : u ∈ greedyFeasibleSet P k)
    (hle : ∀ w ∈ greedyFeasibleSet P k, w ≤ u) :
    greedyStep P k = u := by
  classical
  rw [greedyStep_eq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨u, hu⟩ h]
  exact le_antisymm (csSup_le ⟨u, hu⟩ hle) (le_csSup (bddAbove_greedyFeasibleSet P k) hu)

/-- The greedy mass sequence `greedyStep P` is antitone (nonincreasing). -/
theorem greedyStep_antitone [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) :
    Antitone (greedyStep P) := by
  classical
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [greedyStep_eq (k := k + 1)]
  split_ifs with hne
  · exact csSup_le hne fun _ hu ↦ by simpa using hu.2.1
  · exact greedyStep_nonneg P k

/-- Positivity of `greedyStep P k` is equivalent to nonemptiness of `greedyFeasibleSet P k`. -/
theorem greedyStep_pos_iff_nonempty [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) (k : ℕ) :
    0 < greedyStep P k ↔ (greedyFeasibleSet P k).Nonempty := by
  classical
  constructor
  · intro hk
    by_contra hne
    rw [greedyStep_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hk
    exact lt_irrefl 0 hk
  · rintro ⟨u, hu⟩
    rw [greedyStep_eq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨u, hu⟩ h]
    exact hu.1.trans_le (le_csSup (bddAbove_greedyFeasibleSet P k) hu)

/-- Attainment of the supremum: whenever `greedyFeasibleSet P k` is nonempty, `greedyStep P k`
belongs to `greedyFeasibleSet P k`. -/
theorem greedyStep_mem_feasibleSet [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) {k : ℕ} (hne : (greedyFeasibleSet P k).Nonempty) :
    greedyStep P k ∈ greedyFeasibleSet P k := by
  classical
  let uAst : ℝ := greedyStep P k
  have huAst_eq : uAst = sSup (greedyFeasibleSet P k) := by
    dsimp only [uAst]; rw [greedyStep_eq, ite_eq_left_iff.mpr fun h ↦ absurd hne h]
  refine ⟨(greedyStep_pos_iff_nonempty P k).mpr hne, ?_, ?_⟩
  · change uAst ≤ if k = 0 then 1 else greedyStep P (k - 1)
    rw [huAst_eq]
    exact csSup_le hne fun _ hu ↦ hu.2.1
  · obtain ⟨a, ha_lt, ha_eq⟩ := exists_lt_eq_on_Ioc_infoSpectrumEnvelope P hfin uAst
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let w : ℝ := max a (uAst - ε)
    have hw_lt : w < sSup (greedyFeasibleSet P k) := by
      rw [← huAst_eq]
      exact max_lt ha_lt (sub_lt_self uAst hε)
    obtain ⟨u, hu_mem, hwu⟩ := exists_lt_of_lt_csSup hne hw_lt
    have hu_le : u ≤ uAst := huAst_eq ▸ le_csSup (bddAbove_greedyFeasibleSet P k) hu_mem
    have hu_Ioc : u ∈ Set.Ioc a uAst := ⟨(le_max_left a (uAst - ε)).trans_lt hwu, hu_le⟩
    have huAst_le : uAst ≤ u + ε := by linarith [(le_max_right a (uAst - ε)).trans_lt hwu]
    have hu_sum : (∑ j ∈ Finset.range k, greedyStep P j) + u ≤ infoSpectrumEnvelope P uAst :=
      ha_eq u hu_Ioc ▸ hu_mem.2.2
    linarith

/-- Every finite partial sum of `greedyStep P` is at most `1`. -/
theorem sum_range_greedyStep_le_one [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) (k : ℕ) :
    ∑ j ∈ Finset.range k, greedyStep P j ≤ 1 := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases hne : (greedyFeasibleSet P k).Nonempty
    · exact (greedyStep_mem_feasibleSet P hfin hne).2.2.trans (infoSpectrumEnvelope_le_one P _)
    · have h0 : greedyStep P k = 0 := by
        rw [greedyStep_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      linarith

private lemma sum_lt_one_greedyStep_ge [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) :
    ∀ k : ℕ, ∑ j ∈ Finset.range k, greedyStep P j < 1 →
      min (sInf (infoSpectrumValues P)) (1 - ∑ j ∈ Finset.range k, greedyStep P j) ≤
        (if k = 0 then 1 else greedyStep P (k - 1)) ∧
      min (sInf (infoSpectrumValues P)) (1 - ∑ j ∈ Finset.range k, greedyStep P j) ≤
        greedyStep P k := by
  classical
  let vmin : ℝ := sInf (infoSpectrumValues P)
  have hvmin_pos : 0 < vmin := sInf_infoSpectrumValues_pos P hfin
  have hvmin_le1 : vmin ≤ 1 := infoSpectrumValues_le_one P (sInf_infoSpectrumValues_mem P hfin)
  intro k
  induction k with
  | zero =>
    intro _
    have hcap : min vmin (1 - ∑ j ∈ Finset.range 0, greedyStep P j) ≤ 1 :=
      (min_le_left _ _).trans hvmin_le1
    refine ⟨by simpa only [↓reduceIte] using hcap, ?_⟩
    let u : ℝ := min vmin (1 - ∑ j ∈ Finset.range 0, greedyStep P j)
    have hu_mem : u ∈ greedyFeasibleSet P 0 := by
      refine ⟨lt_min hvmin_pos (by norm_num), by simpa only [↓reduceIte] using hcap, ?_⟩
      rw [infoSpectrumEnvelope_eq_one_of_le_sInf P hfin (min_le_left _ _)]
      linarith [min_le_right vmin (1 - ∑ j ∈ Finset.range 0, greedyStep P j)]
    rw [greedyStep_eq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨u, hu_mem⟩ h]
    exact le_csSup (bddAbove_greedyFeasibleSet P 0) hu_mem
  | succ k ih =>
    intro hk_succ
    have hk : ∑ j ∈ Finset.range k, greedyStep P j < 1 := by
      rw [Finset.sum_range_succ] at hk_succ
      linarith [greedyStep_nonneg P k]
    have hcap : min vmin (1 - ∑ j ∈ Finset.range (k + 1), greedyStep P j) ≤ greedyStep P k := by
      refine le_trans (min_le_min le_rfl ?_) (ih hk).2
      rw [Finset.sum_range_succ]
      linarith [greedyStep_nonneg P k]
    have hcap' : min vmin (1 - ∑ j ∈ Finset.range (k + 1), greedyStep P j) ≤
        (if k + 1 = 0 then 1 else greedyStep P (k + 1 - 1)) := by
      simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] using hcap
    refine ⟨hcap', ?_⟩
    let u : ℝ := min vmin (1 - ∑ j ∈ Finset.range (k + 1), greedyStep P j)
    have hu_mem : u ∈ greedyFeasibleSet P (k + 1) := by
      refine ⟨lt_min hvmin_pos (sub_pos.mpr hk_succ), hcap', ?_⟩
      rw [infoSpectrumEnvelope_eq_one_of_le_sInf P hfin (min_le_left _ _)]
      linarith [min_le_right vmin (1 - ∑ j ∈ Finset.range (k + 1), greedyStep P j)]
    rw [greedyStep_eq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨u, hu_mem⟩ h]
    exact le_csSup (bddAbove_greedyFeasibleSet P (k + 1)) hu_mem

/-- Explicit feasible witness whenever the previous partial sum is strictly less than `1`. -/
theorem min_sInf_one_sub_mem_greedyFeasibleSet [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite)
    {k : ℕ} (hk : ∑ j ∈ Finset.range k, greedyStep P j < 1) :
    min (if k = 0 then 1 else greedyStep P (k - 1))
      (min (sInf (infoSpectrumValues P)) (1 - ∑ j ∈ Finset.range k, greedyStep P j)) ∈
      greedyFeasibleSet P k := by
  have hle := (sum_lt_one_greedyStep_ge P hfin k hk).1
  rw [min_eq_right hle]
  refine ⟨lt_min (sInf_infoSpectrumValues_pos P hfin) (sub_pos.mpr hk), hle, ?_⟩
  rw [infoSpectrumEnvelope_eq_one_of_le_sInf P hfin (min_le_left _ _)]
  linarith [min_le_right (sInf (infoSpectrumValues P)) (1 - ∑ j ∈ Finset.range k, greedyStep P j)]

/-- Whenever `∑ j ∈ Finset.range k, greedyStep P j < 1`, the next step `greedyStep P k` is
strictly positive. -/
theorem greedyStep_pos_of_sum_lt_one [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite)
    {k : ℕ} (hk : ∑ j ∈ Finset.range k, greedyStep P j < 1) :
    0 < greedyStep P k :=
  (greedyStep_pos_iff_nonempty P k).mpr ⟨_, min_sInf_one_sub_mem_greedyFeasibleSet P hfin hk⟩

/-- Whenever `greedyStep P k = 0`, the partial sum `∑ j ∈ Finset.range k, greedyStep P j`
already equals `1`. -/
theorem sum_range_greedyStep_eq_one_of_eq_zero [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite)
    {k : ℕ} (hk : greedyStep P k = 0) :
    ∑ j ∈ Finset.range k, greedyStep P j = 1 := by
  refine le_antisymm (sum_range_greedyStep_le_one P hfin k) ?_
  by_contra hlt; rw [not_le] at hlt
  linarith [greedyStep_pos_of_sum_lt_one P hfin hlt]

private lemma greedyFeasibleSet_le_cap_aux [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) :
    ∀ k : ℕ, ∀ u : ℝ, 0 < u → u ≤ 1 →
      (∑ j ∈ Finset.range k, greedyStep P j) + u ≤ infoSpectrumEnvelope P u →
      u ≤ (if k = 0 then 1 else greedyStep P (k - 1)) := by
  classical
  intro k
  induction k with
  | zero => intro u _ hu1 _; simpa using hu1
  | succ k ih =>
    intro u hu0 hu1 hsum
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hsum_k : (∑ j ∈ Finset.range k, greedyStep P j) + u ≤ infoSpectrumEnvelope P u := by
      rw [Finset.sum_range_succ] at hsum
      linarith [greedyStep_nonneg P k]
    have hu_mem : u ∈ greedyFeasibleSet P k := ⟨hu0, ih u hu0 hu1 hsum_k, hsum_k⟩
    rw [greedyStep_eq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨u, hu_mem⟩ h]
    exact le_csSup (bddAbove_greedyFeasibleSet P k) hu_mem

/-- Equivalence between `PaperLib.PMF.greedyFeasibleSet P k` and the un-capped threshold set on
`(0, 1]`. -/
theorem greedyFeasibleSet_eq_Ioc_one [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) :
    ∀ k : ℕ, greedyFeasibleSet P k =
      { u : ℝ | 0 < u ∧ u ≤ 1 ∧
        (∑ j ∈ Finset.range k, greedyStep P j) + u ≤ infoSpectrumEnvelope P u } := by
  intro k
  ext u
  rw [mem_greedyFeasibleSet, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hu0, hcap, hsum⟩ ↦ ⟨hu0, hcap.trans ?_, hsum⟩,
    fun ⟨hu0, hu1, hsum⟩ ↦ ⟨hu0, greedyFeasibleSet_le_cap_aux P k u hu0 hu1 hsum, hsum⟩⟩
  split_ifs
  · exact le_rfl
  · exact greedyStep_le_one P _

private lemma infoSpectrumEnvelope_lt_sum_of_gt [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    {k : ℕ} {w : ℝ} (hk : greedyStep P k < w) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    infoSpectrumEnvelope P w < (∑ j ∈ Finset.range k, greedyStep P j) + w := by
  classical
  have hwnot : w ∉ greedyFeasibleSet P k := fun hw_mem ↦ by
    have hle : w ≤ greedyStep P k := by
      rw [greedyStep_eq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨w, hw_mem⟩ h]
      exact le_csSup (bddAbove_greedyFeasibleSet P k) hw_mem
    exact hk.not_ge hle
  rw [greedyFeasibleSet_eq_Ioc_one P k, Set.mem_ofPred_eq] at hwnot
  by_contra hle; rw [not_lt] at hle
  exact hwnot ⟨hw0, hw1, hle⟩

private lemma infoSpectrumEnvelope_le_sum_range_succ_of_lt [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) {k : ℕ} (hk : 0 < greedyStep P k) {u : ℝ} (hu : greedyStep P k < u) :
    infoSpectrumEnvelope P u ≤ ∑ j ∈ Finset.range (k + 1), greedyStep P j := by
  rcases lt_or_ge 1 u with h1u | hu1
  · have hzero : infoSpectrumEnvelope P u = 0 :=
      infoSpectrumEnvelope_eq_zero_of_lt P fun v hv ↦
        (infoSpectrumValues_le_one P hv).trans_lt h1u
    rw [hzero]
    exact Finset.sum_nonneg fun j _ ↦ greedyStep_nonneg P j
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let w : ℝ := min u (greedyStep P k + ε)
    have hxw : greedyStep P k < w := lt_min hu (lt_add_of_pos_right _ hε)
    have hlt_sum := infoSpectrumEnvelope_lt_sum_of_gt P hxw (hk.trans hxw)
      ((min_le_left _ _).trans hu1)
    have henv_le : infoSpectrumEnvelope P u ≤ infoSpectrumEnvelope P w :=
      infoSpectrumEnvelope_antitone P (min_le_left _ _)
    have hw_le : w ≤ greedyStep P k + ε := min_le_right _ _
    rw [Finset.sum_range_succ]
    linarith

private lemma greedyStep_le_sSup_values_of_pos [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite)
    {k : ℕ} (hk : 0 < greedyStep P k) :
    greedyStep P k ≤ sSup (infoSpectrumValues P) := by
  by_contra hlt; rw [not_le] at hlt
  have hmem := greedyStep_mem_feasibleSet P hfin ((greedyStep_pos_iff_nonempty P k).mp hk)
  have hzero := infoSpectrumEnvelope_eq_zero_of_sSup_lt P hfin hlt
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, greedyStep P j :=
    Finset.sum_nonneg fun j _ ↦ greedyStep_nonneg P j
  linarith [hmem.2.2]

private lemma infoSpectrumEnvelope_eq_of_notMem_Ico
    (P : ∀ i, PMF (S i)) {x v u : ℝ} (hnot : ∀ w ∈ infoSpectrumValues P, ¬ (x ≤ w ∧ w < v))
    (hxu : x ≤ u) (huv : u ≤ v) :
    infoSpectrumEnvelope P u = infoSpectrumEnvelope P v := by
  rw [infoSpectrumEnvelope_def, infoSpectrumEnvelope_def]
  congr 1; ext i; congr 1
  refine tsum_congr fun s ↦ ?_
  by_cases hs : P i s = 0
  · simp [hs]
  · have hws : (P i s).toReal ∈ infoSpectrumValues P :=
      (mem_infoSpectrumValues P _).mpr ⟨i, s, (P i).mem_support_iff s |>.mpr hs, rfl⟩
    rcases lt_or_ge (P i s).toReal v with hlt | hge
    · have hx_not : ¬ (x ≤ (P i s).toReal) := fun hx ↦ hnot _ hws ⟨hx, hlt⟩
      have hu_not : ¬ (u ≤ (P i s).toReal) := fun hu ↦ hx_not (hxu.trans hu)
      simp [hu_not, hlt.not_ge]
    · simp [huv.trans hge, hge]

/-- At any step `k` whose positive greedy mass `greedyStep P k` does not lie in
`PaperLib.PMF.infoSpectrumValues P`, the prefix sum `∑ j ∈ Finset.range (k + 1), greedyStep P j`
attains `PaperLib.PMF.infoSpectrumEnvelope P (greedyStep P k)`. -/
theorem sum_range_succ_greedyStep_eq_envelope_of_notMem [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite)
    {k : ℕ} (hk_pos : 0 < greedyStep P k)
    (hk_not : greedyStep P k ∉ infoSpectrumValues P) :
    ∑ j ∈ Finset.range (k + 1), greedyStep P j = infoSpectrumEnvelope P (greedyStep P k) := by
  classical
  have hmem := greedyStep_mem_feasibleSet P hfin ((greedyStep_pos_iff_nonempty P k).mp hk_pos)
  have hle_sup := greedyStep_le_sSup_values_of_pos P hfin hk_pos
  let Vge : Finset ℝ :=
    (infoSpectrumValues_finite P hfin).toFinset.filter fun w ↦ greedyStep P k ≤ w
  have hVge : Vge.Nonempty := ⟨sSup (infoSpectrumValues P), Finset.mem_filter.mpr
    ⟨(infoSpectrumValues_finite P hfin).mem_toFinset.mpr (sSup_infoSpectrumValues_mem P hfin),
      hle_sup⟩⟩
  let v : ℝ := Vge.min' hVge
  have hv_mem : v ∈ infoSpectrumValues P :=
    (infoSpectrumValues_finite P hfin).mem_toFinset.mp
      (Finset.mem_filter.mp (Finset.min'_mem Vge hVge)).1
  have hkv_le : greedyStep P k ≤ v := (Finset.mem_filter.mp (Finset.min'_mem Vge hVge)).2
  have hnot_ico : ∀ w ∈ infoSpectrumValues P, ¬ (greedyStep P k ≤ w ∧ w < v) :=
    fun w hw ⟨hkw, hwv⟩ ↦ hwv.not_ge (Finset.min'_le Vge w (Finset.mem_filter.mpr
      ⟨(infoSpectrumValues_finite P hfin).mem_toFinset.mpr hw, hkw⟩))
  let u : ℝ := (greedyStep P k + v) / 2
  have hkv_lt : greedyStep P k < v := lt_of_le_of_ne hkv_le fun h ↦ hk_not (h ▸ hv_mem)
  have hku : greedyStep P k < u := by dsimp only [u]; linarith
  have huv : u ≤ v := by dsimp only [u]; linarith
  have henv_eq : infoSpectrumEnvelope P u = infoSpectrumEnvelope P (greedyStep P k) :=
    (infoSpectrumEnvelope_eq_of_notMem_Ico P hnot_ico hku.le huv).trans
      (infoSpectrumEnvelope_eq_of_notMem_Ico P hnot_ico le_rfl hkv_le).symm
  have hsum_le : ∑ j ∈ Finset.range (k + 1), greedyStep P j ≤
      infoSpectrumEnvelope P (greedyStep P k) := by
    rw [Finset.sum_range_succ]; exact hmem.2.2
  have hsum_ge : infoSpectrumEnvelope P (greedyStep P k) ≤
      ∑ j ∈ Finset.range (k + 1), greedyStep P j :=
    henv_eq ▸ infoSpectrumEnvelope_le_sum_range_succ_of_lt P hk_pos hku
  exact le_antisymm hsum_le hsum_ge

private lemma not_lt_greedyStep_of_disjoint_Ioo [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite)
    {a b : ℝ} (hdisj : Disjoint (Set.Ioo a b) (infoSpectrumValues P))
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂)
    (hk₁ : 0 < greedyStep P k₁ ∧ greedyStep P k₁ ∈ Set.Ioo a b)
    (hk₂ : 0 < greedyStep P k₂ ∧ greedyStep P k₂ ∈ Set.Ioo a b) : False := by
  have hx₁_not : greedyStep P k₁ ∉ infoSpectrumValues P :=
    Set.disjoint_left.mp hdisj hk₁.2
  have hsum₁ := sum_range_succ_greedyStep_eq_envelope_of_notMem P hfin hk₁.1 hx₁_not
  have hx₂_le : greedyStep P k₂ ≤ greedyStep P k₁ := greedyStep_antitone P hlt.le
  have henv_eq : infoSpectrumEnvelope P (greedyStep P k₁) =
      infoSpectrumEnvelope P (greedyStep P k₂) := by
    rcases hx₂_le.eq_or_lt with heq | hx₂_lt
    · rw [heq]
    · exact (infoSpectrumEnvelope_eq_of_notMem_Ico P (fun w hw ⟨hk₂w, hwk₁⟩ ↦ by
        obtain ⟨ha0, _⟩ := Set.mem_Ioo.mp hk₂.2
        obtain ⟨_, hb0⟩ := Set.mem_Ioo.mp hk₁.2
        exact Set.disjoint_left.mp hdisj ⟨lt_of_lt_of_le ha0 hk₂w, lt_trans hwk₁ hb0⟩ hw)
        le_rfl hx₂_le).symm
  have hmem₂ := greedyStep_mem_feasibleSet P hfin ((greedyStep_pos_iff_nonempty P k₂).mp hk₂.1)
  have hsum_le : ∑ j ∈ Finset.range (k₁ + 1), greedyStep P j ≤
      ∑ j ∈ Finset.range k₂, greedyStep P j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt)
      fun _ _ _ ↦ greedyStep_nonneg P _
  linarith [hmem₂.2.2, hk₂.1]

/-- At most one positive greedy step can lie in any open interval `(a, b)` disjoint from
`PaperLib.PMF.infoSpectrumValues P`. -/
theorem subsingleton_greedyStep_Ioo [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite)
    {a b : ℝ} (hdisj : Disjoint (Set.Ioo a b) (infoSpectrumValues P)) :
    { k : ℕ | 0 < greedyStep P k ∧ greedyStep P k ∈ Set.Ioo a b }.Subsingleton := by
  intro k₁ hk₁ k₂ hk₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact False.elim (not_lt_greedyStep_of_disjoint_Ioo P hfin hdisj hlt hk₁ hk₂)
  · rfl
  · exact False.elim (not_lt_greedyStep_of_disjoint_Ioo P hfin hdisj hgt hk₂ hk₁)

private lemma sum_range_first_eq_ge_envelope_sub [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) {v uPlus : ℝ} (hv : v ∈ infoSpectrumValues P) (huPlus_gt : v < uPlus)
    {a : ℕ} (ha : greedyStep P a = v) :
    infoSpectrumEnvelope P uPlus - v ≤ ∑ j ∈ Finset.range a, greedyStep P j := by
  classical
  have hv_pos : 0 < v := infoSpectrumValues_pos P hv
  have hex : ∃ k : ℕ, greedyStep P k = v := ⟨a, ha⟩
  let a₀ : ℕ := Nat.find hex
  have ha₀_eq : greedyStep P a₀ = v := Nat.find_spec hex
  have ha₀_le : a₀ ≤ a := Nat.find_min' hex ha
  have ha₀_sum : infoSpectrumEnvelope P uPlus - v ≤ ∑ j ∈ Finset.range a₀, greedyStep P j := by
    rcases Nat.eq_zero_or_pos a₀ with ha₀0 | ha₀_pos
    · rw [ha₀0, Finset.range_zero, Finset.sum_empty, sub_nonpos]
      rcases (infoSpectrumValues_le_one P hv).eq_or_lt with rfl | hv1
      · refine (infoSpectrumEnvelope_eq_zero_of_lt P fun w hw ↦
          (infoSpectrumValues_le_one P hw).trans_lt huPlus_gt).le.trans zero_le_one
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let w : ℝ := min uPlus (min 1 (v + ε))
        have hvw : v < w := lt_min huPlus_gt (lt_min hv1 (lt_add_of_pos_right v hε))
        have hlt_env := infoSpectrumEnvelope_lt_sum_of_gt P (k := 0) (ha₀0 ▸ ha₀_eq ▸ hvw)
          (hv_pos.trans hvw) ((min_le_right _ _).trans (min_le_left _ _))
        simp only [Finset.range_zero, Finset.sum_empty, zero_add] at hlt_env
        have henv_le : infoSpectrumEnvelope P uPlus ≤ infoSpectrumEnvelope P w :=
          infoSpectrumEnvelope_antitone P (min_le_left _ _)
        have hw_le : w ≤ v + ε := (min_le_right _ _).trans (min_le_right _ _)
        linarith
    · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero ha₀_pos.ne'
      rw [hm_eq]
      have hm_ne : greedyStep P m ≠ v :=
        Nat.find_min hex (by omega : m < a₀)
      have hm_gt : v < greedyStep P m :=
        lt_of_le_of_ne (ha₀_eq ▸ hm_eq ▸ greedyStep_antitone P (Nat.le_succ m)) hm_ne.symm
      rcases lt_or_ge (greedyStep P m) uPlus with hmu | hum
      · have hle := infoSpectrumEnvelope_le_sum_range_succ_of_lt P (hv_pos.trans hm_gt) hmu
        linarith
      · have huPlus_le1 : uPlus ≤ 1 := hum.trans (greedyStep_le_one P m)
        rw [sub_le_iff_le_add]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let w : ℝ := min uPlus (v + ε)
        have hvw : v < w := lt_min huPlus_gt (lt_add_of_pos_right v hε)
        have ha₀_add1 : a₀ = m + 1 := hm_eq
        have hm_lt_w : greedyStep P (m + 1) < w := by
          rw [← ha₀_add1, ha₀_eq]
          exact hvw
        have hlt_env := infoSpectrumEnvelope_lt_sum_of_gt P (k := m + 1)
          hm_lt_w (hv_pos.trans hvw) ((min_le_left _ _).trans huPlus_le1)
        have henv_le : infoSpectrumEnvelope P uPlus ≤ infoSpectrumEnvelope P w :=
          infoSpectrumEnvelope_antitone P (min_le_left _ _)
        have hw_le : w ≤ v + ε := min_le_right _ _
        linarith
  exact ha₀_sum.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ha₀_le)
    fun _ _ _ ↦ greedyStep_nonneg P _)

private lemma envelope_sub_le_card_mul_val [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite)
    {v uPlus : ℝ} (hv : v ∈ infoSpectrumValues P) (huPlus_gt : v < uPlus)
    (hno_between : ∀ w ∈ infoSpectrumValues P, ¬ (v < w ∧ w < uPlus)) :
    infoSpectrumEnvelope P v - infoSpectrumEnvelope P uPlus ≤
      (∑ i : ι, ((hfin i).toFinset.filter fun s ↦ (P i s).toReal = v).card : ℕ) * v := by
  classical
  have hv_pos : 0 < v := infoSpectrumValues_pos P hv
  obtain ⟨i₀, hi₀⟩ := exists_infoSpectrumEnvelope_eq P uPlus
  let Fi₀ : Finset (S i₀) := (hfin i₀).toFinset
  have htail_eq : ∀ u : ℝ, 0 < u →
      (∑' s : S i₀, if u ≤ (P i₀ s).toReal then P i₀ s else 0).toReal =
        ∑ s ∈ Fi₀, if u ≤ (P i₀ s).toReal then (P i₀ s).toReal else 0 := by
    intro u _
    have hzero : ∀ s ∉ Fi₀, (if u ≤ (P i₀ s).toReal then P i₀ s else 0) = 0 := fun s hs ↦ by
      have hp0 : P i₀ s = 0 := (P i₀).apply_eq_zero_iff s |>.mpr
        ((hfin i₀).mem_toFinset.not.mp hs)
      simp [hp0]
    rw [tsum_eq_sum hzero]
    have hcongr : (∑ s ∈ Fi₀, if u ≤ (P i₀ s).toReal then P i₀ s else 0) =
        ∑ s ∈ Fi₀, ENNReal.ofReal (if u ≤ (P i₀ s).toReal then (P i₀ s).toReal else 0) :=
      Finset.sum_congr rfl fun s _ ↦ by
        split_ifs
        · exact (ENNReal.ofReal_toReal ((P i₀).apply_ne_top s)).symm
        · exact ENNReal.ofReal_zero.symm
    rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ by split_ifs <;> positivity),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ ↦ by split_ifs <;> positivity)]
  have hdiff_i₀ :
      (∑' s : S i₀, if v ≤ (P i₀ s).toReal then P i₀ s else 0).toReal -
        (∑' s : S i₀, if uPlus ≤ (P i₀ s).toReal then P i₀ s else 0).toReal =
      (((Fi₀.filter fun s ↦ (P i₀ s).toReal = v).card : ℕ) : ℝ) * v := by
    rw [htail_eq v hv_pos, htail_eq uPlus (hv_pos.trans huPlus_gt), ← Finset.sum_sub_distrib]
    have hterm : ∀ s ∈ Fi₀,
        (if v ≤ (P i₀ s).toReal then (P i₀ s).toReal else 0) -
          (if uPlus ≤ (P i₀ s).toReal then (P i₀ s).toReal else 0) =
        if (P i₀ s).toReal = v then v else 0 := fun s hs ↦ by
      have hws : (P i₀ s).toReal ∈ infoSpectrumValues P :=
        (mem_infoSpectrumValues P _).mpr ⟨i₀, s, (hfin i₀).mem_toFinset.mp hs, rfl⟩
      rcases lt_trichotomy (P i₀ s).toReal v with hlt | heq | hgt
      · simp [hlt.not_ge, (hlt.trans huPlus_gt).not_ge, hlt.ne]
      · simp [heq, huPlus_gt.not_ge]
      · have hu_le : uPlus ≤ (P i₀ s).toReal :=
          not_lt.mp fun hlt_u ↦ hno_between _ hws ⟨hgt, hlt_u⟩
        simp [hgt.le, hu_le, hgt.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (Fi₀.filter fun s ↦ (P i₀ s).toReal = v).card ≤
      ∑ i : ι, ((hfin i).toFinset.filter fun s ↦ (P i s).toReal = v).card :=
    Finset.single_le_sum (f := fun i : ι ↦ ((hfin i).toFinset.filter fun s ↦
      (P i s).toReal = v).card) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  have hcard_le_real : (((Fi₀.filter fun s ↦ (P i₀ s).toReal = v).card : ℕ) : ℝ) * v ≤
      (∑ i : ι, ((hfin i).toFinset.filter fun s ↦ (P i s).toReal = v).card : ℕ) * v :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hv_pos.le
  linarith [infoSpectrumEnvelope_le_tsum P v i₀]

private lemma sum_Icc_greedyStep_bound_of_val [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite)
    {v : ℝ} (hv : v ∈ infoSpectrumValues P) {a b : ℕ} (hab : a ≤ b)
    (ha : greedyStep P a = v) (hb : greedyStep P b = v) :
    ((b - a + 1 : ℕ) : ℝ) * v ≤
      (∑ i : ι, ((hfin i).toFinset.filter fun s ↦ (P i s).toReal = v).card : ℕ) * v + v ∧
    ((∃ k : ℕ, 0 < greedyStep P k ∧ greedyStep P k < v ∧
        ∀ w ∈ infoSpectrumValues P, greedyStep P k ≤ w → v ≤ w) →
      ((b - a + 1 : ℕ) : ℝ) * v <
        (∑ i : ι, ((hfin i).toFinset.filter fun s ↦ (P i s).toReal = v).card : ℕ) * v + v) := by
  classical
  have hv_pos : 0 < v := infoSpectrumValues_pos P hv
  let Vgt : Finset ℝ := (infoSpectrumValues_finite P hfin).toFinset.filter fun w ↦ v < w
  let uPlus : ℝ := if hgt : Vgt.Nonempty then Vgt.min' hgt else v + 1
  have huPlus_gt : v < uPlus := by
    dsimp only [uPlus]
    split_ifs with hgt
    · exact (Finset.mem_filter.mp (Finset.min'_mem Vgt hgt)).2
    · exact lt_add_one v
  have hno_between : ∀ w ∈ infoSpectrumValues P, ¬ (v < w ∧ w < uPlus) := by
    intro w hw ⟨hvw, hwu⟩
    have hw_mem : w ∈ Vgt := Finset.mem_filter.mpr
      ⟨(infoSpectrumValues_finite P hfin).mem_toFinset.mpr hw, hvw⟩
    dsimp only [uPlus] at hwu
    split_ifs at hwu with hgt
    · exact hwu.not_ge (Finset.min'_le Vgt w hw_mem)
    · exact hgt ⟨w, hw_mem⟩
  have ha_sum := sum_range_first_eq_ge_envelope_sub P hv huPlus_gt ha
  have henv_diff := envelope_sub_le_card_mul_val P hfin hv huPlus_gt hno_between
  have hIcc_eq : ∀ j ∈ Finset.Ico a (b + 1), greedyStep P j = v := fun j hj ↦ by
    rw [Finset.mem_Ico, Nat.lt_succ_iff] at hj
    exact le_antisymm (ha ▸ greedyStep_antitone P hj.1) (hb ▸ greedyStep_antitone P hj.2)
  have hsum_split : (∑ j ∈ Finset.range (b + 1), greedyStep P j) -
      (∑ j ∈ Finset.range a, greedyStep P j) = ((b - a + 1 : ℕ) : ℝ) * v := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    have hdisj : Disjoint (Finset.Ico 0 a) (Finset.Ico a (b + 1)) :=
      Finset.Ico_disjoint_Ico_consecutive 0 a (b + 1)
    have hunion : Finset.Ico 0 a ∪ Finset.Ico a (b + 1) = Finset.Ico 0 (b + 1) :=
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) (hab.trans (Nat.le_succ b))
    rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left,
      Finset.sum_congr rfl hIcc_eq, Finset.sum_const, Nat.card_Ico,
      show b + 1 - a = b - a + 1 by omega, nsmul_eq_mul]
  have hb_mem := greedyStep_mem_feasibleSet P hfin
    ((greedyStep_pos_iff_nonempty P b).mp (hb ▸ hv_pos))
  have hb_sum_le : ∑ j ∈ Finset.range (b + 1), greedyStep P j ≤ infoSpectrumEnvelope P v := by
    rw [Finset.sum_range_succ]; simpa only [hb] using hb_mem.2.2
  refine ⟨by linarith, ?_⟩
  rintro ⟨k, hk_pos, hkv, hk_min⟩
  have hk_not : greedyStep P k ∉ infoSpectrumValues P := fun hkV ↦
    hkv.not_ge (hk_min _ hkV le_rfl)
  have hk_sum := sum_range_succ_greedyStep_eq_envelope_of_notMem P hfin hk_pos hk_not
  have henv_kv : infoSpectrumEnvelope P (greedyStep P k) = infoSpectrumEnvelope P v :=
    infoSpectrumEnvelope_eq_of_notMem_Ico P
      (fun w hw ⟨hkw, hwv⟩ ↦ hwv.not_ge (hk_min w hw hkw)) le_rfl hkv.le
  have hbk : b < k := by
    by_contra hkb; rw [not_lt] at hkb
    exact hkv.not_ge (hb ▸ greedyStep_antitone P hkb)
  have hsum_bk : ∑ j ∈ Finset.range (b + 1), greedyStep P j ≤
      ∑ j ∈ Finset.range k, greedyStep P j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hbk)
      fun _ _ _ ↦ greedyStep_nonneg P _
  have hb_sum_lt : ∑ j ∈ Finset.range (b + 1), greedyStep P j < infoSpectrumEnvelope P v := by
    rw [← henv_kv, ← hk_sum, Finset.sum_range_succ _ k]
    linarith [hk_pos, hsum_bk]
  linarith [hb_sum_lt, hb_sum_le]

private lemma ncard_setOf_le_of_finset_le {A : Set ℕ} {M : ℕ}
    (hfin_bound : ∀ F : Finset ℕ, (∀ k ∈ F, k ∈ A) → F.card ≤ M) :
    A.ncard ≤ M := by
  classical
  by_contra hlt; rw [not_le] at hlt
  rcases Set.finite_or_infinite A with hfin_set | hinf_set
  · have hle := hfin_bound hfin_set.toFinset fun k hk ↦ hfin_set.mem_toFinset.mp hk
    rw [Set.ncard_eq_toFinset_card _ hfin_set] at hlt
    omega
  · obtain ⟨F, hFsub, hFcard⟩ := hinf_set.exists_subset_card_eq (M + 1)
    have hle := hfin_bound F fun k hk ↦ hFsub hk
    omega

private lemma card_fiber_eq_ncard [Fintype ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) {v : ℝ} (hv : v ∈ infoSpectrumValues P) :
    (∑ i : ι, ((hfin i).toFinset.filter fun s ↦ (P i s).toReal = v).card) =
      ∑ i : ι, { s : S i | (P i s).toReal = v }.ncard := by
  classical
  have hv_pos : 0 < v := infoSpectrumValues_pos P hv
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hset : ({ s : S i | (P i s).toReal = v } : Set (S i)) =
      ↑((hfin i).toFinset.filter fun s ↦ (P i s).toReal = v) := by
    ext s
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, (hfin i).mem_toFinset,
      (P i).mem_support_iff]
    refine ⟨fun hs ↦ ⟨fun hp0 ↦ ?_, hs⟩, fun h ↦ h.2⟩
    rw [hp0, ENNReal.toReal_zero] at hs
    linarith
  rw [hset, Set.ncard_coe_finset]

/-- For each positive mass value `v ∈ PMF.infoSpectrumValues P` with total multiplicity
`c = ∑ i, {s | (P i s).toReal = v}.ncard`, at most `c + 1` greedy steps can equal `v`. -/
theorem ncard_greedyStep_eq_val_le [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) {v : ℝ} (hv : v ∈ infoSpectrumValues P) :
    { k : ℕ | greedyStep P k = v }.ncard ≤
      (∑ i : ι, { s : S i | (P i s).toReal = v }.ncard) + 1 := by
  classical
  have hv_pos : 0 < v := infoSpectrumValues_pos P hv
  let c : ℕ := ∑ i : ι, ((hfin i).toFinset.filter fun s ↦ (P i s).toReal = v).card
  rw [← card_fiber_eq_ncard P hfin hv]
  refine ncard_setOf_le_of_finset_le fun F hF ↦ ?_
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp
  · let a := F.min' hFne
    let b := F.max' hFne
    have hab : a ≤ b := Finset.min'_le F b (Finset.max'_mem F hFne)
    have hmul := (sum_Icc_greedyStep_bound_of_val P hfin hv hab
      (hF a (Finset.min'_mem F hFne)) (hF b (Finset.max'_mem F hFne))).1
    have hcast : ((b - a + 1 : ℕ) : ℝ) * v ≤ ((c + 1 : ℕ) : ℝ) * v := by
      rw [Nat.cast_add c 1, Nat.cast_one, add_mul, one_mul]
      exact hmul
    have hd_le : b - a + 1 ≤ c + 1 := by
      exact_mod_cast le_of_mul_le_mul_right hcast hv_pos
    have hsub : F ⊆ Finset.Icc a b := fun k hk ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le F k hk, Finset.le_max' F k hk⟩
    exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega) |>.trans hd_le

/-- If a positive greedy step occurs in the open interval immediately below
`v ∈ infoSpectrumValues P`, then at most `c` greedy steps can equal `v`. -/
theorem ncard_greedyStep_eq_val_le_of_exists_lt [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) {v : ℝ} (hv : v ∈ infoSpectrumValues P)
    (hgap : ∃ k : ℕ, 0 < greedyStep P k ∧ greedyStep P k < v ∧
      ∀ w ∈ infoSpectrumValues P, greedyStep P k ≤ w → v ≤ w) :
    { k : ℕ | greedyStep P k = v }.ncard ≤
      ∑ i : ι, { s : S i | (P i s).toReal = v }.ncard := by
  classical
  have hv_pos : 0 < v := infoSpectrumValues_pos P hv
  let c : ℕ := ∑ i : ι, ((hfin i).toFinset.filter fun s ↦ (P i s).toReal = v).card
  rw [← card_fiber_eq_ncard P hfin hv]
  refine ncard_setOf_le_of_finset_le fun F hF ↦ ?_
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp
  · let a := F.min' hFne
    let b := F.max' hFne
    have hab : a ≤ b := Finset.min'_le F b (Finset.max'_mem F hFne)
    have hmul := (sum_Icc_greedyStep_bound_of_val P hfin hv hab
      (hF a (Finset.min'_mem F hFne)) (hF b (Finset.max'_mem F hFne))).2 hgap
    have hcast : ((b - a + 1 : ℕ) : ℝ) * v < ((c + 1 : ℕ) : ℝ) * v := by
      rw [Nat.cast_add c 1, Nat.cast_one, add_mul, one_mul]
      exact hmul
    have hd_lt : b - a + 1 < c + 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right hcast hv_pos.le
    have hsub : F ⊆ Finset.Icc a b := fun k hk ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le F k hk, Finset.le_max' F k hk⟩
    exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega) |>.trans
      (Nat.lt_succ_iff.mp hd_lt)

private lemma card_ceilV_fiber_le [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) (G : Finset ℕ) (hG : ∀ k ∈ G, 0 < greedyStep P k)
    (ceilV : ℝ → ℝ)
    (hceil_ge : ∀ k ∈ G, greedyStep P k ≤ ceilV (greedyStep P k))
    (hceil_min : ∀ k ∈ G, ∀ w ∈ infoSpectrumValues P,
      greedyStep P k ≤ w → ceilV (greedyStep P k) ≤ w)
    {v : ℝ} (hv : v ∈ infoSpectrumValues P) :
    (G.filter fun k ↦ ceilV (greedyStep P k) = v).card ≤
      (∑ i : ι, ((hfin i).toFinset.filter fun s ↦ (P i s).toReal = v).card) + 1 := by
  classical
  have hv_pos : 0 < v := infoSpectrumValues_pos P hv
  let Kv := G.filter fun k ↦ ceilV (greedyStep P k) = v
  let Dv := Kv.filter fun k ↦ greedyStep P k = v
  let Ev := Kv.filter fun k ↦ greedyStep P k < v
  have hKv_sub : Kv ⊆ Dv ∪ Ev := fun k hk ↦ by
    have hkG : k ∈ G := (Finset.mem_filter.mp hk).1
    have hk_eq : ceilV (greedyStep P k) = v := (Finset.mem_filter.mp hk).2
    rcases (hk_eq ▸ hceil_ge k hkG).eq_or_lt with h1 | h2
    · exact Finset.mem_union_left Ev (Finset.mem_filter.mpr ⟨hk, h1⟩)
    · exact Finset.mem_union_right Dv (Finset.mem_filter.mpr ⟨hk, h2⟩)
  have hEv_le : Ev.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    obtain ⟨hk₁K, hk₁_lt⟩ := Finset.mem_filter.mp hk₁
    obtain ⟨hk₁G, hk₁_eq⟩ := Finset.mem_filter.mp hk₁K
    obtain ⟨hk₂K, hk₂_lt⟩ := Finset.mem_filter.mp hk₂
    obtain ⟨hk₂G, hk₂_eq⟩ := Finset.mem_filter.mp hk₂K
    have hk₁_not : greedyStep P k₁ ∉ infoSpectrumValues P := fun hV ↦
      hk₁_lt.not_ge (hk₁_eq ▸ hceil_min k₁ hk₁G _ hV le_rfl)
    have hk₂_not : greedyStep P k₂ ∉ infoSpectrumValues P := fun hV ↦
      hk₂_lt.not_ge (hk₂_eq ▸ hceil_min k₂ hk₂G _ hV le_rfl)
    have henv₁ : infoSpectrumEnvelope P (greedyStep P k₁) = infoSpectrumEnvelope P v :=
      infoSpectrumEnvelope_eq_of_notMem_Ico P
        (fun w hw ⟨hkw, hwv⟩ ↦ hwv.not_ge (hk₁_eq ▸ hceil_min k₁ hk₁G w hw hkw))
        le_rfl (hk₁_eq ▸ hceil_ge k₁ hk₁G)
    have henv₂ : infoSpectrumEnvelope P (greedyStep P k₂) = infoSpectrumEnvelope P v :=
      infoSpectrumEnvelope_eq_of_notMem_Ico P
        (fun w hw ⟨hkw, hwv⟩ ↦ hwv.not_ge (hk₂_eq ▸ hceil_min k₂ hk₂G w hw hkw))
        le_rfl (hk₂_eq ▸ hceil_ge k₂ hk₂G)
    have hsum₁ := (sum_range_succ_greedyStep_eq_envelope_of_notMem P hfin
      (hG k₁ hk₁G) hk₁_not).trans henv₁
    have hsum₂ := (sum_range_succ_greedyStep_eq_envelope_of_notMem P hfin
      (hG k₂ hk₂G) hk₂_not).trans henv₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exfalso
      have hsum_le : ∑ j ∈ Finset.range (k₁ + 1), greedyStep P j ≤
          ∑ j ∈ Finset.range k₂, greedyStep P j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt)
          fun _ _ _ ↦ greedyStep_nonneg P _
      rw [Finset.sum_range_succ] at hsum₂
      linarith [hG k₂ hk₂G]
    · rfl
    · exfalso
      have hsum_le : ∑ j ∈ Finset.range (k₂ + 1), greedyStep P j ≤
          ∑ j ∈ Finset.range k₁, greedyStep P j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hgt)
          fun _ _ _ ↦ greedyStep_nonneg P _
      rw [Finset.sum_range_succ] at hsum₁
      linarith [hG k₁ hk₁G]
  rcases Dv.eq_empty_or_nonempty with hDv | hDv
  · calc
      Kv.card ≤ (Dv ∪ Ev).card := Finset.card_le_card hKv_sub
      _ ≤ Dv.card + Ev.card := Finset.card_union_le Dv Ev
      _ = Ev.card := by simp [hDv]
      _ ≤ 1 := hEv_le
      _ ≤ (∑ i : ι, ((hfin i).toFinset.filter fun s ↦ (P i s).toReal = v).card) + 1 :=
        Nat.le_add_left 1 _
  · let a := Dv.min' hDv
    let b := Dv.max' hDv
    have hab : a ≤ b := Finset.min'_le Dv b (Finset.max'_mem Dv hDv)
    have hDv_sub : Dv ⊆ Finset.Icc a b := fun k hk ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le Dv k hk, Finset.le_max' Dv k hk⟩
    have hDv_card : Dv.card ≤ b - a + 1 :=
      (Finset.card_le_card hDv_sub).trans_eq (by rw [Nat.card_Icc]; omega)
    have hbound := sum_Icc_greedyStep_bound_of_val P hfin hv hab
      (Finset.mem_filter.mp (Finset.min'_mem Dv hDv)).2
      (Finset.mem_filter.mp (Finset.max'_mem Dv hDv)).2
    let c : ℕ := ∑ i : ι, ((hfin i).toFinset.filter fun s ↦ (P i s).toReal = v).card
    rcases Ev.eq_empty_or_nonempty with hEv | ⟨k, hkEv⟩
    · have hcast : ((b - a + 1 : ℕ) : ℝ) * v ≤ ((c + 1 : ℕ) : ℝ) * v := by
        rw [Nat.cast_add c 1, Nat.cast_one, add_mul, one_mul]
        exact hbound.1
      have hd_le : b - a + 1 ≤ c + 1 := by
        exact_mod_cast le_of_mul_le_mul_right hcast hv_pos
      calc
        Kv.card ≤ (Dv ∪ Ev).card := Finset.card_le_card hKv_sub
        _ ≤ Dv.card + Ev.card := Finset.card_union_le Dv Ev
        _ = Dv.card := by simp [hEv]
        _ ≤ b - a + 1 := hDv_card
        _ ≤ c + 1 := hd_le
    · obtain ⟨hkK, hk_lt⟩ := Finset.mem_filter.mp hkEv
      obtain ⟨hkG, hk_eq⟩ := Finset.mem_filter.mp hkK
      have hgap : ∃ k' : ℕ, 0 < greedyStep P k' ∧ greedyStep P k' < v ∧
          ∀ w ∈ infoSpectrumValues P, greedyStep P k' ≤ w → v ≤ w :=
        ⟨k, hG k hkG, hk_lt, fun w hw hkw ↦ hk_eq ▸ hceil_min k hkG w hw hkw⟩
      have hcast : ((b - a + 1 : ℕ) : ℝ) * v < ((c + 1 : ℕ) : ℝ) * v := by
        rw [Nat.cast_add c 1, Nat.cast_one, add_mul, one_mul]
        exact hbound.2 hgap
      have hd_lt : b - a + 1 < c + 1 := by
        exact_mod_cast lt_of_mul_lt_mul_right hcast hv_pos.le
      calc
        Kv.card ≤ (Dv ∪ Ev).card := Finset.card_le_card hKv_sub
        _ ≤ Dv.card + Ev.card := Finset.card_union_le Dv Ev
        _ ≤ (b - a + 1) + 1 := add_le_add hDv_card hEv_le
        _ ≤ c + 1 := Nat.succ_le_of_lt hd_lt

private lemma finset_card_pos_greedyStep_le [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) (G : Finset ℕ) (hG : ∀ k ∈ G, 0 < greedyStep P k) :
    G.card ≤ 2 * ∑ i : ι, (P i).support.ncard := by
  classical
  let Vfin : Finset ℝ := (infoSpectrumValues_finite P hfin).toFinset
  let ceilV : ℝ → ℝ := fun x ↦
    if hx : (Vfin.filter fun w ↦ x ≤ w).Nonempty then (Vfin.filter fun w ↦ x ≤ w).min' hx else 0
  have hceil_ex : ∀ k ∈ G, (Vfin.filter fun w ↦ greedyStep P k ≤ w).Nonempty := fun k hk ↦
    ⟨sSup (infoSpectrumValues P), Finset.mem_filter.mpr
      ⟨(infoSpectrumValues_finite P hfin).mem_toFinset.mpr (sSup_infoSpectrumValues_mem P hfin),
        greedyStep_le_sSup_values_of_pos P hfin (hG k hk)⟩⟩
  have hceil_mem : ∀ k ∈ G, ceilV (greedyStep P k) ∈ Vfin := fun k hk ↦ by
    have hne := hceil_ex k hk
    dsimp only [ceilV]
    rw [dite_eq_left hne]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
  have hceil_ge : ∀ k ∈ G, greedyStep P k ≤ ceilV (greedyStep P k) := fun k hk ↦ by
    have hne := hceil_ex k hk
    dsimp only [ceilV]
    rw [dite_eq_left hne]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hceil_min : ∀ k ∈ G, ∀ w ∈ infoSpectrumValues P,
      greedyStep P k ≤ w → ceilV (greedyStep P k) ≤ w := fun k hk w hw hkw ↦ by
    have hne := hceil_ex k hk
    dsimp only [ceilV]
    rw [dite_eq_left hne]
    exact Finset.min'_le _ w
      (Finset.mem_filter.mpr ⟨(infoSpectrumValues_finite P hfin).mem_toFinset.mpr hw, hkw⟩)
  rw [Finset.card_eq_sum_card_fiberwise hceil_mem]
  have hsum_le : (∑ v ∈ Vfin, (G.filter fun k ↦ ceilV (greedyStep P k) = v).card) ≤
      Vfin.card + ∑ i : ι, (P i).support.ncard := by
    calc
      (∑ v ∈ Vfin, (G.filter fun k ↦ ceilV (greedyStep P k) = v).card)
        ≤ ∑ v ∈ Vfin,
            ((∑ i : ι, ((hfin i).toFinset.filter fun s ↦ (P i s).toReal = v).card) + 1) :=
          Finset.sum_le_sum fun v hv_fin ↦ card_ceilV_fiber_le P hfin G hG ceilV hceil_ge
            hceil_min ((infoSpectrumValues_finite P hfin).mem_toFinset.mp hv_fin)
      _ = (∑ v ∈ Vfin, ∑ i : ι, ((hfin i).toFinset.filter fun s ↦ (P i s).toReal = v).card) +
            Vfin.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = (∑ i : ι, ∑ v ∈ Vfin, ((hfin i).toFinset.filter fun s ↦ (P i s).toReal = v).card) +
            Vfin.card := by rw [Finset.sum_comm]
      _ = (∑ i : ι, (hfin i).toFinset.card) + Vfin.card := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          refine (Finset.card_eq_sum_card_fiberwise fun s hs ↦ ?_).symm
          exact (infoSpectrumValues_finite P hfin).mem_toFinset.mpr
            ((mem_infoSpectrumValues P _).mpr ⟨i, s, (hfin i).mem_toFinset.mp hs, rfl⟩)
      _ = Vfin.card + ∑ i : ι, (P i).support.ncard := by
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Set.ncard_eq_toFinset_card _ (hfin i)]
  have hVfin_le : Vfin.card ≤ ∑ i : ι, (P i).support.ncard := by
    have hVsub : Vfin ⊆ Finset.univ.biUnion fun i : ι ↦
        (hfin i).toFinset.image fun s ↦ (P i s).toReal := by
      intro v hv
      obtain ⟨i, s, hs, rfl⟩ := (mem_infoSpectrumValues P v).mp
        ((infoSpectrumValues_finite P hfin).mem_toFinset.mp hv)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_image_of_mem _ ((hfin i).mem_toFinset.mpr hs)⟩
    calc
      Vfin.card
        ≤ (Finset.univ.biUnion fun i : ι ↦
            (hfin i).toFinset.image fun s ↦ (P i s).toReal).card := Finset.card_le_card hVsub
      _ ≤ ∑ i : ι, ((hfin i).toFinset.image fun s ↦ (P i s).toReal).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i : ι, (hfin i).toFinset.card :=
          Finset.sum_le_sum fun i _ ↦ Finset.card_image_le
      _ = ∑ i : ι, (P i).support.ncard :=
          Finset.sum_congr rfl fun i _ ↦ (Set.ncard_eq_toFinset_card _ (hfin i)).symm
  omega

/-- Linear step bound: `greedyStep P k = 0` for all `k ≥ 2 * ∑ i, (P i).support.ncard`. -/
theorem greedyStep_eq_zero_of_two_mul_sum_ncard_le [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite)
    {k : ℕ} (hk : 2 * ∑ i : ι, (P i).support.ncard ≤ k) :
    greedyStep P k = 0 := by
  refine le_antisymm ?_ (greedyStep_nonneg P k)
  by_contra hpos; rw [not_le] at hpos
  let N : ℕ := 2 * ∑ i : ι, (P i).support.ncard
  have hG : ∀ j ∈ Finset.range (N + 1), 0 < greedyStep P j := fun j hj ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    exact hpos.trans_le (greedyStep_antitone P (hj.trans hk))
  have hcard := finset_card_pos_greedyStep_le P hfin (Finset.range (N + 1)) hG
  rw [Finset.card_range] at hcard
  omega

/-- Finite termination at `N = 2 * ∑ i, (P i).support.ncard`: the partial sum of `greedyStep P`
over `Finset.range (2 * ∑ i, (P i).support.ncard)` equals `1`. -/
theorem sum_range_two_mul_sum_ncard_greedyStep_eq_one [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite) :
    ∑ k ∈ Finset.range (2 * ∑ i : ι, (P i).support.ncard), greedyStep P k = 1 :=
  sum_range_greedyStep_eq_one_of_eq_zero P hfin
    (greedyStep_eq_zero_of_two_mul_sum_ncard_le P hfin le_rfl)

/-- The greedy mass sequence sums to `1`: `∑' k, greedyStep P k = 1`. -/
theorem tsum_greedyStep_eq_one [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) :
    ∑' k : ℕ, greedyStep P k = 1 := by
  let N : ℕ := 2 * ∑ i : ι, (P i).support.ncard
  rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ ?_]
  · exact sum_range_two_mul_sum_ncard_greedyStep_eq_one P hfin
  · rw [Finset.mem_range, not_lt] at hk
    exact greedyStep_eq_zero_of_two_mul_sum_ncard_le P hfin hk

private lemma hasSum_greedyStep [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) :
    HasSum (fun k : ℕ ↦ ENNReal.ofReal (greedyStep P k)) 1 := by
  let N : ℕ := 2 * ∑ i : ι, (P i).support.ncard
  rw [ENNReal.hasSum_iff_tendsto_nat]
  have hconst : ∀ n : ℕ, N ≤ n →
      (∑ k ∈ Finset.range n, ENNReal.ofReal (greedyStep P k)) = 1 := fun n hn ↦ by
    have hsplit : (∑ k ∈ Finset.range n, ENNReal.ofReal (greedyStep P k)) =
        ∑ k ∈ Finset.range N, ENNReal.ofReal (greedyStep P k) :=
      (Finset.sum_subset (Finset.range_mono hn) fun k _ hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        rw [greedyStep_eq_zero_of_two_mul_sum_ncard_le P hfin hk, ENNReal.ofReal_zero]).symm
    rw [hsplit, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ greedyStep_nonneg P k),
      sum_range_two_mul_sum_ncard_greedyStep_eq_one P hfin, ENNReal.ofReal_one]
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (hconst n hn).symm⟩)

/-- Greedy maximal distribution `PaperLib.PMF.greedyInfoMaximal P` on `ℕ` for a nonempty finite
family `P : ∀ i, PMF (S i)` of finitely supported distributions. -/
def greedyInfoMaximal [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (greedyStep P k), hasSum_greedyStep P hfin⟩

/-- Pointwise evaluation of `PaperLib.PMF.greedyInfoMaximal P`. -/
@[simp]
theorem greedyInfoMaximal_apply [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) (k : ℕ) :
    greedyInfoMaximal P hfin k = ENNReal.ofReal (greedyStep P k) := by
  rw [greedyInfoMaximal]
  rfl

private lemma greedyInfoMaximal_toReal_eq [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) (k : ℕ) :
    (greedyInfoMaximal P hfin k).toReal = greedyStep P k := by
  rw [greedyInfoMaximal_apply, ENNReal.toReal_ofReal (greedyStep_nonneg P k)]

/-- The point masses of `PaperLib.PMF.greedyInfoMaximal P` are antitone (nonincreasing) on `ℕ`. -/
theorem greedyInfoMaximal_antitone [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) :
    Antitone (fun k ↦ (greedyInfoMaximal P hfin k).toReal) := by
  intro j k hjk
  dsimp only
  rw [greedyInfoMaximal_toReal_eq, greedyInfoMaximal_toReal_eq]
  exact greedyStep_antitone P hjk

/-- The decreasing mass rearrangement of `PaperLib.PMF.greedyInfoMaximal P` coincides with its own
mass sequence on `ℕ`. -/
theorem greedyInfoMaximal_sortedMass [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) (k : ℕ) :
    sortedMass (greedyInfoMaximal P hfin) k = (greedyInfoMaximal P hfin k).toReal := by
  rw [greedyInfoMaximal_toReal_eq]
  have hiff : ∀ {u : ℝ}, 0 < u →
      (u ≤ sortedMass (greedyInfoMaximal P hfin) k ↔ u ≤ greedyStep P k) := by
    intro u hu
    rw [le_sortedMass_iff_of_pos (greedyInfoMaximal P hfin) k hu]
    simp_rw [greedyInfoMaximal_toReal_eq]
    refine ⟨fun hcard ↦ ?_, fun huk ↦ ?_⟩
    · by_contra hlt; rw [not_le] at hlt
      have hsub : {n : ℕ | u ≤ greedyStep P n} ⊆ (Finset.range k : Set ℕ) := fun n hn ↦ by
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hkn; rw [not_lt] at hkn
        have hnu : u ≤ greedyStep P n := hn
        linarith [greedyStep_antitone P hkn]
      have hle_k := (Set.encard_le_encard hsub).trans_eq
        (by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range])
      have hcontra' : k + 1 ≤ k := by exact_mod_cast hcard.trans hle_k
      omega
    · have hsub : (Finset.range (k + 1) : Set ℕ) ⊆ {n : ℕ | u ≤ greedyStep P n} := fun n hn ↦ by
        rw [Finset.coe_range, Set.mem_Iio] at hn
        exact huk.trans (greedyStep_antitone P (by omega))
      exact (by simp : (k + 1 : ℕ∞) = ((Finset.range (k + 1)).card : ℕ∞)).trans_le
        ((Set.encard_coe_eq_coe_finsetCard _).symm.trans_le (Set.encard_le_encard hsub))
  rcases (greedyStep_nonneg P k).eq_or_lt with hm0 | hm_pos
  · rw [← hm0]
    rcases (sortedMass_nonneg (greedyInfoMaximal P hfin) k).eq_or_lt with hs0 | hs_pos
    · exact hs0.symm
    · linarith [(hiff hs_pos).mp le_rfl]
  · have h1 : greedyStep P k ≤ sortedMass (greedyInfoMaximal P hfin) k := (hiff hm_pos).mpr le_rfl
    exact le_antisymm ((hiff (hm_pos.trans_le h1)).mp le_rfl) h1

/-- Feasibility: `PaperLib.PMF.greedyInfoMaximal P` precedes every `P i` in the
information-spectrum preorder (`PaperLib.PMF.InfoSpectrumLe`). -/
theorem greedyInfoMaximal_infoSpectrumLe [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) (i : ι) :
    InfoSpectrumLe (greedyInfoMaximal P hfin) (P i) := by
  refine (mem_infoSpectrumFeasible P (greedyInfoMaximal P hfin)).mp ?_ i
  rw [mem_infoSpectrumFeasible_iff_prefixSum_le]
  intro k hk
  simp_rw [greedyInfoMaximal_sortedMass, greedyInfoMaximal_toReal_eq] at hk ⊢
  rw [Finset.sum_range_succ]
  exact (greedyStep_mem_feasibleSet P hfin ((greedyStep_pos_iff_nonempty P k).mp hk)).2.2

/-- **Majorization optimality of `PaperLib.PMF.greedyInfoMaximal P`:** every distribution
`Q : PMF Y` in the information-spectrum lower-bound family
`∀ i, PaperLib.PMF.InfoSpectrumLe Q (P i)` is majorized by `PaperLib.PMF.greedyInfoMaximal P`. -/
theorem majorizedBy_greedyInfoMaximal [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) {Y : Type*} (Q : PMF Y)
    (hQ : ∀ i : ι, InfoSpectrumLe Q (P i)) :
    MajorizedBy Q (greedyInfoMaximal P hfin) := by
  classical
  have hQ_prefix := (forall_infoSpectrumLe_iff_prefixSum_le P Q).mp hQ
  rw [majorizedBy_def]
  simp_rw [greedyInfoMaximal_sortedMass, greedyInfoMaximal_toReal_eq]
  by_contra hnot
  push Not at hnot
  let k₀ : ℕ := Nat.find hnot
  have hk₀_gt : ∑ j ∈ Finset.range k₀, greedyStep P j < ∑ j ∈ Finset.range k₀, sortedMass Q j :=
    Nat.find_spec hnot
  have hk₀_pos : 0 < k₀ := by
    by_contra hk0
    have hk0' : k₀ = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk0'] at hk₀_gt
    simp at hk₀_gt
  obtain ⟨k, hk₀_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_pos.ne'
  rw [hk₀_eq] at hk₀_gt
  have hk_le : ∑ j ∈ Finset.range k, sortedMass Q j ≤ ∑ j ∈ Finset.range k, greedyStep P j :=
    not_lt.mp (Nat.find_min hnot (by omega : k < k₀))
  have hstep_lt : greedyStep P k < sortedMass Q k := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hk₀_gt
    linarith
  have hQk_pos : 0 < sortedMass Q k := (greedyStep_nonneg P k).trans_lt hstep_lt
  have hQk_sum : ∑ j ∈ Finset.range (k + 1), sortedMass Q j ≤
      infoSpectrumEnvelope P (sortedMass Q k) := hQ_prefix k hQk_pos
  have hex_j : ∃ j : ℕ, greedyStep P j < sortedMass Q k := ⟨k, hstep_lt⟩
  let j₀ : ℕ := Nat.find hex_j
  have hj₀_lt : greedyStep P j₀ < sortedMass Q k := Nat.find_spec hex_j
  have hj₀_le : j₀ ≤ k := Nat.find_min' hex_j hstep_lt
  have hcap_j₀ : sortedMass Q k ≤ (if j₀ = 0 then 1 else greedyStep P (j₀ - 1)) := by
    rcases Nat.eq_zero_or_pos j₀ with hj0 | hjpos
    · simp [hj0, sortedMass_le_one Q k]
    · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
      have hm0 : j₀ ≠ 0 := hjpos.ne'
      have hm_sub : j₀ - 1 = m := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0, hm_sub]
      exact not_lt.mp (Nat.find_min hex_j (by omega : m < j₀))
  have hj₀_not_mem : sortedMass Q k ∉ greedyFeasibleSet P j₀ := fun hmem ↦ by
    have hle : sortedMass Q k ≤ greedyStep P j₀ := by
      rw [greedyStep_eq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨sortedMass Q k, hmem⟩ h]
      exact le_csSup (bddAbove_greedyFeasibleSet P j₀) hmem
    exact hj₀_lt.not_ge hle
  have hgt_j₀ :
      infoSpectrumEnvelope P (sortedMass Q k) <
        (∑ j ∈ Finset.range j₀, greedyStep P j) + sortedMass Q k := by
    by_contra hle; rw [not_lt] at hle
    exact hj₀_not_mem ⟨hQk_pos, hcap_j₀, hle⟩
  let g : ℝ := infoSpectrumEnvelope P (sortedMass Q k) - ∑ j ∈ Finset.range j₀, greedyStep P j
  have hg_lt : g < sortedMass Q k := by dsimp only [g]; linarith
  have henv_j₀ :
      infoSpectrumEnvelope P (sortedMass Q k) ≤ ∑ j ∈ Finset.range (j₀ + 1), greedyStep P j := by
    rw [Finset.sum_range_succ]
    rcases le_or_gt g 0 with hg0 | hg_pos
    · have hg_le0 : infoSpectrumEnvelope P (sortedMass Q k) -
          ∑ j ∈ Finset.range j₀, greedyStep P j ≤ 0 := hg0
      linarith [greedyStep_nonneg P j₀]
    · have hg_mem : g ∈ greedyFeasibleSet P j₀ := by
        refine ⟨hg_pos, hg_lt.le.trans hcap_j₀, ?_⟩
        rw [add_sub_cancel]
        exact infoSpectrumEnvelope_antitone P hg_lt.le
      have hg_le : g ≤ greedyStep P j₀ := by
        rw [greedyStep_eq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨g, hg_mem⟩ h]
        exact le_csSup (bddAbove_greedyFeasibleSet P j₀) hg_mem
      have hg_eq : infoSpectrumEnvelope P (sortedMass Q k) -
          ∑ j ∈ Finset.range j₀, greedyStep P j ≤ greedyStep P j₀ := hg_le
      linarith
  have hsum_j₀_k :
      ∑ j ∈ Finset.range (j₀ + 1), greedyStep P j ≤
        ∑ j ∈ Finset.range (k + 1), greedyStep P j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj₀_le))
      fun _ _ _ ↦ greedyStep_nonneg P _
  have hk₀_gt' : ∑ j ∈ Finset.range (k + 1), greedyStep P j <
      ∑ j ∈ Finset.range (k + 1), sortedMass Q j := hk₀_gt
  linarith

/-- Linear support cardinality bound:
`(PaperLib.PMF.greedyInfoMaximal P hfin).support.ncard ≤ 2 * ∑ i, (P i).support.ncard`. -/
theorem greedyInfoMaximal_support_ncard_le [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) :
    (greedyInfoMaximal P hfin).support.ncard ≤ 2 * ∑ i : ι, (P i).support.ncard := by
  let N : ℕ := 2 * ∑ i : ι, (P i).support.ncard
  have hsub : (greedyInfoMaximal P hfin).support ⊆ (Finset.range N : Set ℕ) := by
    intro k hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hNk; rw [not_lt] at hNk
    have h0 : greedyInfoMaximal P hfin k = 0 := by
      rw [greedyInfoMaximal_apply, greedyStep_eq_zero_of_two_mul_sum_ncard_le P hfin hNk,
        ENNReal.ofReal_zero]
    exact ((greedyInfoMaximal P hfin).mem_support_iff k).mp hk h0
  exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
    (by rw [Set.ncard_coe_finset, Finset.card_range])

/-- Linear support cardinality bound on finite alphabets `[∀ i, Finite (S i)]`. -/
theorem greedyInfoMaximal_support_card_le [Fintype ι] [Nonempty ι] [∀ i, Finite (S i)]
    (P : ∀ i, PMF (S i)) :
    (greedyInfoMaximal P fun i ↦ Set.toFinite (P i).support).support.ncard ≤
      2 * ∑ i : ι, (P i).support.ncard :=
  greedyInfoMaximal_support_ncard_le P fun i ↦ Set.toFinite (P i).support

end GreedyInfoMaximal

end PaperLib.PMF

/-! ### 2. Rényi Entropy Minimality and Concrete Benchmark Witness -/

namespace PaperLib.InformationTheory

open _root_.InformationTheory PaperLib.PMF

section GreedyOptimality

variable {ι : Type*} {S : ι → Type*}

/-- **Rényi entropy minimality of `PaperLib.PMF.greedyInfoMaximal P`:** for every distribution
`Q : PMF Y` satisfying `∀ i, PaperLib.PMF.InfoSpectrumLe Q (P i)` and every extended order
`α ∈ [0, ∞]`, `pmfRenyiEntropy α (PaperLib.PMF.greedyInfoMaximal P hfin) ≤ pmfRenyiEntropy α Q`. -/
theorem pmfRenyiEntropy_greedyInfoMaximal_le [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite)
    {Y : Type*} (Q : PMF Y) (hQ : ∀ i : ι, InfoSpectrumLe Q (P i)) (α : ℝ≥0∞) :
    pmfRenyiEntropy α (greedyInfoMaximal P hfin) ≤ pmfRenyiEntropy α Q :=
  pmfRenyiEntropy_le_of_majorizedBy (majorizedBy_greedyInfoMaximal P hfin Q hQ) α

/-- **Base-2 Rényi entropy minimality of `PaperLib.PMF.greedyInfoMaximal P`:** for every
distribution `Q : PMF Y` satisfying `∀ i, PaperLib.PMF.InfoSpectrumLe Q (P i)` and every extended
order `α ∈ [0, ∞]`,
`pmfRenyiEntropyBits α (PaperLib.PMF.greedyInfoMaximal P hfin) ≤ pmfRenyiEntropyBits α Q`. -/
theorem pmfRenyiEntropyBits_greedyInfoMaximal_le [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite)
    {Y : Type*} (Q : PMF Y) (hQ : ∀ i : ι, InfoSpectrumLe Q (P i)) (α : ℝ≥0∞) :
    pmfRenyiEntropyBits α (greedyInfoMaximal P hfin) ≤ pmfRenyiEntropyBits α Q :=
  pmfRenyiEntropyBits_le_of_majorizedBy (majorizedBy_greedyInfoMaximal P hfin Q hQ) α

private lemma upperTail_fintype_eq {X : Type*} [Fintype X] (p : PMF X) (u : ℝ) :
    (∑' x : X, if u ≤ (p x).toReal then p x else 0).toReal =
      ∑ x : X, if u ≤ (p x).toReal then (p x).toReal else 0 := by
  rw [tsum_fintype]
  have hcongr : (∑ x : X, if u ≤ (p x).toReal then p x else 0) =
      ∑ x : X, ENNReal.ofReal (if u ≤ (p x).toReal then (p x).toReal else 0) :=
    Finset.sum_congr rfl fun x _ ↦ by
      split_ifs
      · exact (ENNReal.ofReal_toReal (p.apply_ne_top x)).symm
      · exact ENNReal.ofReal_zero.symm
  rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> positivity),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)]

/-- Non-vacuity benchmark witness: on `Fin 2`, for `P₀ = (1/2, 1/4, 1/4)` and
`P₁ = (3/8, 3/8, 1/4)`, `PaperLib.PMF.greedyInfoMaximal P` is feasible, has support cardinality `4`,
and majorizes the uniform distribution on `Fin 4`. -/
private theorem exists_greedyInfoMaximal_witness :
    ∃ (P : ∀ _ : Fin 2, PMF (Fin 3)) (hfin : ∀ i, (P i).support.Finite) (Q : PMF (Fin 4)),
      (∀ i, InfoSpectrumLe (greedyInfoMaximal P hfin) (P i)) ∧
      (∀ i, InfoSpectrumLe Q (P i)) ∧
      MajorizedBy Q (greedyInfoMaximal P hfin) ∧
      (greedyInfoMaximal P hfin).support.ncard = 4 := by
  let v0 : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let v1 : Fin 3 → ℝ := ![3 / 8, 3 / 8, 1 / 4]
  have hw0_sum : ∑ j : Fin 3, ENNReal.ofReal (v0 j) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by fin_cases j <;> norm_num [v0]]
    norm_num [v0, Fin.sum_univ_three]
  have hw1_sum : ∑ j : Fin 3, ENNReal.ofReal (v1 j) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by fin_cases j <;> norm_num [v1]]
    norm_num [v1, Fin.sum_univ_three]
  let P0 : PMF (Fin 3) := _root_.PMF.ofFintype (fun j ↦ ENNReal.ofReal (v0 j)) hw0_sum
  let P1 : PMF (Fin 3) := _root_.PMF.ofFintype (fun j ↦ ENNReal.ofReal (v1 j)) hw1_sum
  let P : Fin 2 → PMF (Fin 3) := ![P0, P1]
  let hfin : ∀ i : Fin 2, (P i).support.Finite := fun i ↦ Set.toFinite (P i).support
  have hQ_sum : ∑ _j : Fin 4, ENNReal.ofReal (1 / 4) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  let Q : PMF (Fin 4) := _root_.PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 4)) hQ_sum
  have hQ_feas : ∀ i : Fin 2, InfoSpectrumLe Q (P i) := by
    rw [forall_infoSpectrumLe_iff_prefixSum_le P Q]
    intro k hk
    have hq_le : sortedMass Q k ≤ 1 / 4 := by
      have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
      rcases lt_or_ge k 4 with hk4 | hk4
      · let e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
        rw [sortedMass_eq_decSort_of_fintype Q e ⟨k, hk4⟩]
        have hconst : (fun x : Fin (Fintype.card (Fin 4)) ↦ (Q (e x)).toReal) =
            fun _ ↦ (1 / 4 : ℝ) := by
          ext x; simp [Q]
        rw [hconst, TauCeti.decSort_eq_self_of_antitone (fun _ _ _ ↦ le_rfl)]
      · rw [sortedMass_eq_zero_of_card_le Q (hcard ▸ hk4)]
        norm_num
    have hk0 : k < 4 := by
      by_contra h4; rw [not_lt] at h4
      rw [sortedMass_eq_zero_of_card_le Q (by simpa using h4)] at hk
      exact lt_irrefl 0 hk
    have hsum_le : ∑ j ∈ Finset.range (k + 1), sortedMass Q j ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : k + 1 ≤ 4))
        fun _ _ _ ↦ sortedMass_nonneg Q _).trans_eq <| by
        rw [← tsum_sortedMass_eq_one Q]
        exact (tsum_eq_sum fun j hj ↦ sortedMass_eq_zero_of_card_le Q
          (by rw [Finset.mem_range, not_lt] at hj; simpa using hj)).symm
    have henv1 : infoSpectrumEnvelope P (sortedMass Q k) = 1 :=
      infoSpectrumEnvelope_eq_one_of_le P fun v hv ↦ by
        obtain ⟨i, s, _, rfl⟩ := (mem_infoSpectrumValues P v).mp hv
        refine hq_le.trans ?_
        fin_cases i <;> fin_cases s <;> simp [P, P0, P1, v0, v1] <;> norm_num
    linarith
  have henv : ∀ u : ℝ, infoSpectrumEnvelope P u =
      if u ≤ 1 / 4 then 1 else if u ≤ 3 / 8 then 1 / 2 else 0 := by
    intro u
    have hP0 : (∑' s : Fin 3, if u ≤ (P 0 s).toReal then P 0 s else 0).toReal =
        if u ≤ 1 / 4 then 1 else if u ≤ 1 / 2 then 1 / 2 else 0 := by
      rw [upperTail_fintype_eq, Fin.sum_univ_three]
      have h0 : (P 0 0).toReal = 1 / 2 := by simp [P, P0, v0]
      have h1 : (P 0 1).toReal = 1 / 4 := by simp [P, P0, v0]
      have h2 : (P 0 2).toReal = 1 / 4 := by simp [P, P0, v0]
      rw [h0, h1, h2]
      by_cases h4 : u ≤ 1 / 4
      · have h2' : u ≤ 1 / 2 := le_trans h4 (by norm_num)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2' h, ite_eq_left_iff.mpr fun h ↦ absurd h4 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h4 h]
        norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h4,
          ite_eq_right_iff.mpr fun h ↦ absurd h h4]
        by_cases h2' : u ≤ 1 / 2
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2' h]
          norm_num
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2']
          norm_num
    have hP1 : (∑' s : Fin 3, if u ≤ (P 1 s).toReal then P 1 s else 0).toReal =
        if u ≤ 1 / 4 then 1 else if u ≤ 3 / 8 then 3 / 4 else 0 := by
      rw [upperTail_fintype_eq, Fin.sum_univ_three]
      have h0 : (P 1 0).toReal = 3 / 8 := by simp [P, P1, v1]; norm_num
      have h1 : (P 1 1).toReal = 3 / 8 := by simp [P, P1, v1]; norm_num
      have h2 : (P 1 2).toReal = 1 / 4 := by simp [P, P1, v1]
      rw [h0, h1, h2]
      by_cases h4 : u ≤ 1 / 4
      · have h8 : u ≤ 3 / 8 := le_trans h4 (by norm_num)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h8 h, ite_eq_left_iff.mpr fun h ↦ absurd h4 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h4 h]
        norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h4,
          ite_eq_right_iff.mpr fun h ↦ absurd h h4]
        by_cases h8 : u ≤ 3 / 8
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h8 h, ite_eq_left_iff.mpr fun h ↦ absurd h8 h]
          norm_num
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h8,
            ite_eq_right_iff.mpr fun h ↦ absurd h h8]
          norm_num
    have hiInf2 : ∀ f : Fin 2 → ℝ, (⨅ i : Fin 2, f i) = min (f 0) (f 1) := fun f ↦
      le_antisymm
        (le_min (ciInf_le (Set.Finite.bddBelow (Set.finite_range f)) 0)
          (ciInf_le (Set.Finite.bddBelow (Set.finite_range f)) 1))
        (le_ciInf fun i ↦ by fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _])
    rw [infoSpectrumEnvelope_def, hiInf2, hP0, hP1]
    by_cases h4 : u ≤ 1 / 4
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h4 h, ite_eq_left_iff.mpr fun h ↦ absurd h4 h,
        ite_eq_left_iff.mpr fun h ↦ absurd h4 h]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h4,
        ite_eq_right_iff.mpr fun h ↦ absurd h h4, ite_eq_right_iff.mpr fun h ↦ absurd h h4]
      by_cases h8 : u ≤ 3 / 8
      · have h2' : u ≤ 1 / 2 := le_trans h8 (by norm_num)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2' h, ite_eq_left_iff.mpr fun h ↦ absurd h8 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h8 h]
        norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h8,
          ite_eq_right_iff.mpr fun h ↦ absurd h h8]
        by_cases h2' : u ≤ 1 / 2
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2' h]
          norm_num
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2']
          norm_num
  have hstep0 : greedyStep P 0 = 3 / 8 := by
    refine greedyStep_eq_of_mem_of_le P (by rw [mem_greedyFeasibleSet, henv]; norm_num) ?_
    intro u hu
    rw [mem_greedyFeasibleSet, henv] at hu
    simp only [↓reduceIte, Finset.range_zero, Finset.sum_empty, zero_add] at hu
    by_contra hlt; rw [not_le] at hlt
    split_ifs at hu <;> norm_num at hu hlt <;> linarith
  have hstep1 : greedyStep P 1 = 1 / 4 := by
    refine greedyStep_eq_of_mem_of_le P
      (by rw [mem_greedyFeasibleSet, Finset.sum_range_one, hstep0, henv]; norm_num) ?_
    intro u hu
    rw [mem_greedyFeasibleSet, Finset.sum_range_one, hstep0, henv] at hu
    by_contra hlt; rw [not_le] at hlt
    split_ifs at hu <;> norm_num at hu hlt <;> linarith
  have hstep2 : greedyStep P 2 = 1 / 4 := by
    refine greedyStep_eq_of_mem_of_le P
      (by rw [mem_greedyFeasibleSet, Finset.sum_range_succ, Finset.sum_range_one,
        hstep0, hstep1, henv]; norm_num) ?_
    intro u hu
    rw [mem_greedyFeasibleSet] at hu
    simpa [hstep1] using hu.2.1
  have hstep3 : greedyStep P 3 = 1 / 8 := by
    have hsum3 : ∑ j ∈ Finset.range 3, greedyStep P j = 7 / 8 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        hstep0, hstep1, hstep2]
      norm_num
    refine greedyStep_eq_of_mem_of_le P
      (by rw [mem_greedyFeasibleSet, hsum3, hstep2, henv]; norm_num) ?_
    intro u hu
    rw [mem_greedyFeasibleSet, hsum3, henv] at hu
    split_ifs at hu <;> norm_num at hu <;> linarith
  have hstep4 : greedyStep P 4 = 0 := by
    refine le_antisymm ?_ (greedyStep_nonneg P 4)
    by_contra hpos; rw [not_le] at hpos
    obtain ⟨u, hu⟩ := (greedyStep_pos_iff_nonempty P 4).mp hpos
    rw [mem_greedyFeasibleSet, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hstep0, hstep1, hstep2, hstep3] at hu
    linarith [infoSpectrumEnvelope_le_one P u]
  have hsupp : (greedyInfoMaximal P hfin).support = (Finset.range 4 : Set ℕ) := by
    ext k
    rw [(greedyInfoMaximal P hfin).mem_support_iff, greedyInfoMaximal_apply,
      Finset.coe_range, Set.mem_Iio]
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · by_contra hk4; rw [not_lt] at hk4
      have hk0 : greedyStep P k = 0 :=
        le_antisymm (hstep4 ▸ greedyStep_antitone P hk4) (greedyStep_nonneg P k)
      exact hk (by simp [hk0])
    · have hpos : 0 < greedyStep P k := by
        interval_cases k
        · rw [hstep0]; norm_num
        · rw [hstep1]; norm_num
        · rw [hstep2]; norm_num
        · rw [hstep3]; norm_num
      simp [hpos]
  refine ⟨P, hfin, Q, greedyInfoMaximal_infoSpectrumLe P hfin, hQ_feas,
    majorizedBy_greedyInfoMaximal P hfin Q hQ_feas, ?_⟩
  rw [hsupp, Set.ncard_coe_finset, Finset.card_range]

end GreedyOptimality

end PaperLib.InformationTheory

end
